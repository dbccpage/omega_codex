import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
section
open scoped Pointwise Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Fn
theorem fg_sub {B : Type} [CommGroup B] [Group.FG B] (S : Subgroup B) : S.FG := by
  have : Module.Finite ℤ (Additive B) := Module.Finite.iff_addGroup_fg.2 inferInstance
  have h2 := IsNoetherian.noetherian (R := ℤ) (M := Additive B) (AddSubgroup.toIntSubmodule (Subgroup.toAddSubgroup S))
  rw [Submodule.fg_iff_addSubgroup_fg] at h2
  exact (Subgroup.fg_iff_add_fg S).2 (by simpa using h2)
theorem core {G X : Type} [CommGroup G] [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    (r : G →* X) (σ : G →* G) (U : Subgroup X) (hU : IsOpen (U : Set X)) (hfg : Group.FG (U.comap r))
    {C : Set X} (hC : IsCompact C) :
    ∃ F : Set G, F.Finite ∧ ∀ a, σ a = a → r a ∈ C → ∃ f ∈ F, ∃ s, σ s = s ∧ a = f * s * s := by
  classical
  let H : Subgroup G := U.comap r ⊓ MonoidHom.eqLocus σ (MonoidHom.id G)
  have hHO : H ≤ U.comap r := inf_le_left
  have hH : Group.FG H := by
    have := (Group.fg_iff_subgroup_fg _).2 (fg_sub (H.subgroupOf (U.comap r)))
    exact Group.fg_of_surjective (f := (Subgroup.subgroupOfEquivOfLe hHO).toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe hHO).surjective
  let P : Subgroup H := (powMonoidHom 2 : H →* H).range
  have hfin : Finite (H ⧸ P) := by
    refine CommGroup.finite_of_fg_isMulTorsion _ fun x => ?_
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨h, rfl⟩
  obtain ⟨t, -, ht⟩ := hC.elim_nhds_subcover (fun x => x • (U : Set X))
    fun x _ => (hU.smul x).mem_nhds ⟨1, U.one_mem, by simp⟩
  let pk : X → G := fun x => if h : ∃ a, σ a = a ∧ r a ∈ x • (U : Set X) then h.choose else 1
  let rep : H ⧸ P → H := Quotient.out
  refine ⟨(fun p : X × (H ⧸ P) => pk p.1 * (rep p.2 : G)) '' ((t : Set X) ×ˢ Set.univ),
    (t.finite_toSet.prod Set.finite_univ).image _, fun a ha hc => ?_⟩
  obtain ⟨x, hx, hax⟩ := Set.mem_iUnion₂.1 (ht hc)
  have hex : ∃ a, σ a = a ∧ r a ∈ x • (U : Set X) := ⟨a, ha, hax⟩
  have hb : pk x = hex.choose := dif_pos hex
  obtain ⟨hb1, hb2⟩ := hex.choose_spec
  rw [← hb] at hb1 hb2
  set b := pk x
  obtain ⟨u, hu, eu⟩ := hb2
  obtain ⟨u', hu', eu'⟩ := hax
  have hh : b⁻¹ * a ∈ H := by
    refine ⟨?_, ?_⟩
    · show r (b⁻¹ * a) ∈ U
      rw [map_mul, map_inv, ← eu, ← eu']
      simp only [smul_eq_mul, mul_inv_rev]
      have : u⁻¹ * x⁻¹ * (x * u') = u⁻¹ * u' := by group
      rw [this]
      exact U.mul_mem (U.inv_mem hu) hu'
    · show σ (b⁻¹ * a) = b⁻¹ * a
      rw [map_mul, map_inv, hb1, ha]
  let q : H ⧸ P := QuotientGroup.mk ⟨_, hh⟩
  have hq : (QuotientGroup.mk (rep q) : H ⧸ P) = q := QuotientGroup.out_eq' q
  obtain ⟨s, hs⟩ := QuotientGroup.eq.1 hq
  refine ⟨_, ⟨(x, q), ⟨hx, trivial⟩, rfl⟩, s.1, s.2.2, ?_⟩
  have e := congrArg Subtype.val hs
  have e' : (s : G) * s = (rep q : G)⁻¹ * (b⁻¹ * a) := by simpa [pow_two] using e
  show a = b * (rep q : G) * s * s
  rw [mul_assoc, mul_assoc]
  rw [show (rep q : G) * ((s : G) * s) = (rep q : G) * ((rep q : G)⁻¹ * (b⁻¹ * a)) by rw [e']]
  group
theorem core' {B Y : Type} [Group B] [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] (r : B →* Y) (Cg : Subgroup B)
    (hc : ∀ a ∈ Cg, ∀ b ∈ Cg, a * b = b * a) (σ : B → B) (h1 : ∀ a ∈ Cg, σ a ∈ Cg)
    (h2 : ∀ a ∈ Cg, ∀ b ∈ Cg, σ (a * b) = σ a * σ b) (U : Subgroup Y) (hU : IsOpen (U : Set Y))
    (hfg : Group.FG ↥(U.comap r ⊓ Cg)) {C : Set Y} (hC : IsCompact C) :
    ∃ F : Set B, F.Finite ∧ ∀ a ∈ Cg, σ a = a → r a ∈ C → ∃ f ∈ F, f ∈ Cg ∧ ∃ s ∈ Cg, σ s = s ∧ a = f * s * s := by
  letI : CommGroup Cg := { (inferInstance : Group Cg) with mul_comm := fun a b => Subtype.ext (hc _ a.2 _ b.2) }
  let r' : Cg →* Y := r.comp Cg.subtype
  let σ' : Cg →* Cg := MonoidHom.mk' (fun a => ⟨σ a, h1 _ a.2⟩) fun a b => Subtype.ext (h2 _ a.2 _ b.2)
  have hfg' : Group.FG (U.comap r') := by
    let φ : ↥(U.comap r ⊓ Cg) →* ↥(U.comap r') :=
      MonoidHom.mk' (fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩) fun _ _ => rfl
    exact Group.fg_of_surjective (f := φ) fun y => ⟨⟨y.1.1, y.2, y.1.2⟩, rfl⟩
  obtain ⟨F, hF, h⟩ := core r' σ' U hU hfg' hC
  refine ⟨Subtype.val '' F, hF.image _, fun a ha e hr => ?_⟩
  obtain ⟨f, hf, s, hs, es⟩ := h ⟨a, ha⟩ (Subtype.ext e) hr
  exact ⟨f, ⟨f, hf, rfl⟩, f.2, s, s.2, congrArg Subtype.val hs, congrArg Subtype.val es⟩
structure Dat {B Y : Type} [Group B] [Group Y] [TopologicalSpace Y] (r : B →* Y) (γ : B) : Prop where
  inj : Function.Injective r
  comm : ∀ x y : Y, Commute x (r γ) → Commute y (r γ) → Commute x y
  cc : ∃ C : Set Y, IsCompact C ∧ ∀ k, Commute k (r γ) → ∃ l c, Commute l γ ∧ c ∈ C ∧ k = r l * c
  fg : ∃ U : Subgroup Y, IsOpen (U : Set Y) ∧ Group.FG ↥(U.comap r ⊓ Subgroup.centralizer {γ})
theorem Dat.map {B Y B' Y' : Type} [Group B] [Group Y] [TopologicalSpace Y] [Group B'] [Group Y'] [TopologicalSpace Y']
    {r : B →* Y} {r' : B' →* Y'} (e : Y ≃ₜ* Y') (β : B ≃* B') (h : ∀ b, e (r b) = r' (β b)) {γ : B}
    (D : Dat r' (β γ)) : Dat r γ := by
  have cY : ∀ {x : Y}, Commute x (r γ) → Commute (e x) (r' (β γ)) := fun {x} hx => by
    rw [← h]; exact hx.map e
  have cY' : ∀ {x : Y}, Commute (e x) (r' (β γ)) → Commute x (r γ) := fun {x} hx => by
    rw [← h] at hx; exact e.injective (by simpa [Commute, SemiconjBy] using hx)
  have cB : ∀ {l : B'}, Commute l (β γ) → Commute (β.symm l) γ := fun {l} hl => by
    have := hl.map β.symm
    simpa using this
  refine ⟨fun a b hab => β.injective (D.inj ?_), fun x y hx hy => ?_, ?_, ?_⟩
  · rw [← h, ← h, hab]
  · exact e.injective (by simpa [Commute, SemiconjBy] using D.comm _ _ (cY hx) (cY hy))
  · obtain ⟨C, hC, hcc⟩ := D.cc
    refine ⟨e.symm '' C, hC.image e.symm.continuous, fun k hk => ?_⟩
    obtain ⟨l, c, hl, hc, hkc⟩ := hcc _ (cY hk)
    refine ⟨β.symm l, e.symm c, cB hl, ⟨c, hc, rfl⟩, e.injective ?_⟩
    rw [hkc, map_mul, h]; simp
  · obtain ⟨U, hU, hfg⟩ := D.fg
    refine ⟨U.comap e.toMulEquiv.toMonoidHom, hU.preimage e.continuous, ?_⟩
    let φ : ↥(U.comap r' ⊓ Subgroup.centralizer {β γ}) →*
        ↥((U.comap e.toMulEquiv.toMonoidHom).comap r ⊓ Subgroup.centralizer {γ}) :=
      MonoidHom.mk' (fun x => ⟨β.symm x.1, by
        refine ⟨?_, ?_⟩
        · show e (r (β.symm x.1)) ∈ U
          rw [h]; simpa using x.2.1
        · show _ ∈ Subgroup.centralizer {γ}
          rw [Subgroup.mem_centralizer_singleton_iff]
          exact (cB (Subgroup.mem_centralizer_singleton_iff.1 x.2.2 : _ = _)).eq⟩) fun a b => Subtype.ext (map_mul β.symm _ _)
    refine Group.fg_of_surjective (f := φ) fun y => ⟨⟨β y.1, ?_, ?_⟩, Subtype.ext (β.symm_apply_apply _)⟩
    · show r' (β y.1) ∈ U
      rw [← h]; exact y.2.1
    · show _ ∈ Subgroup.centralizer {β γ}
      rw [Subgroup.mem_centralizer_singleton_iff]
      have := Subgroup.mem_centralizer_singleton_iff.1 y.2.2
      have := (show Commute y.1 γ from this).map β
      exact this.eq
end UnitaryBaseChange.Fn
end
end
section
open scoped Pointwise Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Fn
section grp
variable {G : Type} [Group G]
theorem sig_comm {d d' t : G} (h : (d' * d⁻¹) * t = t * (d' * d⁻¹)) :
    (d⁻¹ * t * d) * (d'⁻¹ * d) = (d'⁻¹ * d) * (d⁻¹ * t * d) := by
  have h' := (show Commute (d' * d⁻¹) t from h).inv_left.eq
  simp only [mul_inv_rev, inv_inv] at h'
  calc _ = d⁻¹ * (t * (d * d'⁻¹)) * d := by group
    _ = _ := by rw [← h']; group
theorem quo_comm {d d' e e' : G} (h1 : d'⁻¹ * d = e'⁻¹ * e) (h3 : d' * d⁻¹ = e' * e⁻¹) :
    (d⁻¹ * e) * (d'⁻¹ * d) = (d'⁻¹ * d) * (d⁻¹ * e) := by
  rw [h1]
  have : e * e'⁻¹ = d * d'⁻¹ := by
    have := congrArg (·⁻¹) h3
    simpa using this.symm
  calc _ = d⁻¹ * (e * e'⁻¹) * e := by group
    _ = d'⁻¹ * e := by rw [this]; group
    _ = (d'⁻¹ * d) * (d⁻¹ * e) := by group
    _ = _ := by rw [h1]
end grp
variable {B Y : Type} [Group B] [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [StarMul B] [StarMul Y]
  {r : B →* Y}
theorem Dat.cmB {γ : B} (D : Dat r γ) : ∀ a ∈ Subgroup.centralizer {γ}, ∀ b ∈ Subgroup.centralizer {γ}, a * b = b * a := by
  intro a ha b hb
  have ha' : Commute a γ := Subgroup.mem_centralizer_singleton_iff.1 ha
  have hb' : Commute b γ := Subgroup.mem_centralizer_singleton_iff.1 hb
  exact D.inj (by simpa [Commute, SemiconjBy] using D.comm _ _ (ha'.map r) (hb'.map r))
theorem tw (hr : ∀ b, r (star b) = star (r b)) (hs : Continuous (star : Y → Y)) {γ δ₀ : B} (D : Dat r γ)
    (hp : SimpleTraceFormula.IsTwistedConjProperMod (Subgroup.centralizer {r γ}).subtype id (r γ)) (h0 : (star δ₀)⁻¹ * δ₀ = γ) {Q : Set Y}
    (hQ : IsCompact Q) : ∃ F : Set B, F.Finite ∧ ∀ δ, (star δ)⁻¹ * δ = γ → (∃ x, star x * r δ * x ∈ Q) →
      ∃ f ∈ F, ∃ b, δ = star b * f * b := by
  obtain ⟨C₀, hC₀, hcc⟩ := D.cc
  obtain ⟨U, hU, hfg⟩ := D.fg
  have cmB := D.cmB
  obtain ⟨Q₃, hQ₃, hP⟩ := hp ((fun y => (star y)⁻¹ * y) '' Q) (hQ.image ((hs.inv).mul continuous_id))
  let f : Y × Y × Y → Y := fun p => (r δ₀)⁻¹ * (star p.1)⁻¹ * (star p.2.1)⁻¹ * p.2.2 * p.2.1⁻¹ * p.1⁻¹
  have hf : Continuous f := by
    have h1 : Continuous fun p : Y × Y × Y => p.1 := continuous_fst
    have h2 : Continuous fun p : Y × Y × Y => p.2.1 := continuous_fst.comp continuous_snd
    have h3 : Continuous fun p : Y × Y × Y => p.2.2 := continuous_snd.comp continuous_snd
    exact ((((continuous_const.mul (hs.comp h1).inv).mul (hs.comp h2).inv).mul h3).mul h2.inv).mul h1.inv
  have g1 : star γ = star δ₀ * δ₀⁻¹ := by rw [← h0]; simp [star_mul, star_inv]
  let σ : B → B := fun a => δ₀⁻¹ * star a * δ₀
  have h1 : ∀ a ∈ Subgroup.centralizer {γ}, σ a ∈ Subgroup.centralizer {γ} := fun a ha => by
    rw [Subgroup.mem_centralizer_singleton_iff] at ha ⊢
    have e := congrArg star ha
    simp only [star_mul] at e
    rw [g1] at e
    rw [← h0]
    exact sig_comm e
  have h2 : ∀ a ∈ Subgroup.centralizer {γ}, ∀ b ∈ Subgroup.centralizer {γ}, σ (a * b) = σ a * σ b := fun a ha b hb => by
    show δ₀⁻¹ * star (a * b) * δ₀ = δ₀⁻¹ * star a * δ₀ * (δ₀⁻¹ * star b * δ₀)
    rw [cmB a ha b hb, star_mul]; group
  have hσσ : ∀ a ∈ Subgroup.centralizer {γ}, σ (σ a) = a := fun a ha => by
    rw [Subgroup.mem_centralizer_singleton_iff] at ha
    show δ₀⁻¹ * star (δ₀⁻¹ * star a * δ₀) * δ₀ = a
    simp only [star_mul, star_inv, star_star]
    calc _ = (δ₀⁻¹ * star δ₀) * a * ((star δ₀)⁻¹ * δ₀) := by group
      _ = γ⁻¹ * a * γ := by rw [← h0]; congr 2; group
      _ = γ⁻¹ * (γ * a) := by rw [mul_assoc, ha]
      _ = a := by group
  obtain ⟨F₀, hF₀, hF⟩ := core' r _ cmB σ h1 h2 U hU hfg ((hC₀.prod (hQ₃.prod hQ)).image hf)
  refine ⟨(δ₀ * ·) '' F₀, hF₀.image _, fun δ hδ ⟨x, hx⟩ => ?_⟩
  have g2 : star γ = star δ * δ⁻¹ := by rw [← hδ]; simp [star_mul, star_inv]
  have ha : δ₀⁻¹ * δ ∈ Subgroup.centralizer {γ} := by
    rw [Subgroup.mem_centralizer_singleton_iff, ← h0]
    exact quo_comm (h0.trans hδ.symm) (g1.symm.trans g2)
  have hσa : σ (δ₀⁻¹ * δ) = δ₀⁻¹ * δ := by
    show δ₀⁻¹ * star (δ₀⁻¹ * δ) * δ₀ = δ₀⁻¹ * δ
    simp only [star_mul, star_inv]
    calc _ = δ₀⁻¹ * star δ * ((star δ₀)⁻¹ * δ₀) := by group
      _ = δ₀⁻¹ * star δ * ((star δ)⁻¹ * δ) := by rw [h0, hδ]
      _ = _ := by group
  have hrγ : r γ = (star (r δ))⁻¹ * r δ := by rw [← hδ, map_mul, map_inv, hr]
  obtain ⟨t, c₃, hc₃, hx'⟩ := hP x ⟨_, hx, by
    simp only [star_mul, star_star, id, hrγ]; group⟩
  have ht : Commute (t : Y) (r γ) := Subgroup.mem_centralizer_singleton_iff.1 t.2
  obtain ⟨l, c₀, hl, hc₀, hk⟩ := hcc t ht
  have hl' : l ∈ Subgroup.centralizer {γ} := Subgroup.mem_centralizer_singleton_iff.2 hl
  have hxe : x = r l * c₀ * c₃ := by rw [hx']; exact congrArg (· * c₃) hk
  set a' := σ l * (δ₀⁻¹ * δ) * l with ha'
  have m1 : a' ∈ Subgroup.centralizer {γ} := mul_mem (mul_mem (h1 _ hl') ha) hl'
  have m2 : σ a' = a' := by
    rw [ha', h2 _ (mul_mem (h1 _ hl') ha) _ hl', h2 _ (h1 _ hl') _ ha, hσσ _ hl', hσa]
    have c1 := cmB _ hl' _ (h1 _ hl')
    have c2 := cmB _ hl' _ ha
    have c3 := cmB _ ha _ (h1 _ hl')
    calc l * (δ₀⁻¹ * δ) * σ l = (δ₀⁻¹ * δ) * (l * σ l) := by rw [c2]; group
      _ = (δ₀⁻¹ * δ) * (σ l * l) := by rw [c1]
      _ = (δ₀⁻¹ * δ) * σ l * l := by group
      _ = _ := by rw [c3]
  have m3 : r a' = f (c₀, c₃, star x * r δ * x) := by
    simp only [f, ha', σ, hxe, map_mul, map_inv, hr, star_mul, star_star]; group
  obtain ⟨f₀, hf₀, hf₀', s, hs', hσs, e⟩ := hF a' m1 m2 (by
    rw [m3]; exact ⟨_, ⟨hc₀, hc₃, hx⟩, rfl⟩)
  refine ⟨_, ⟨f₀, hf₀, rfl⟩, s * l⁻¹, ?_⟩
  have e1 : star s * δ₀ = δ₀ * s := by
    have : δ₀⁻¹ * star s * δ₀ = s := hσs
    calc _ = δ₀ * (δ₀⁻¹ * star s * δ₀) := by group
      _ = _ := by rw [this]
  have e2 : δ₀ * a' = star l * δ * l := by
    simp only [ha', σ]; group
  simp only [star_mul, star_inv]
  calc δ = (star l)⁻¹ * (star l * δ * l) * l⁻¹ := by group
    _ = (star l)⁻¹ * (δ₀ * (f₀ * s * s)) * l⁻¹ := by rw [← e2, e]
    _ = (star l)⁻¹ * (δ₀ * (s * f₀) * s) * l⁻¹ := by rw [cmB _ hf₀' _ hs']; group
    _ = (star l)⁻¹ * ((star s * δ₀) * f₀ * s) * l⁻¹ := by rw [e1]; group
    _ = _ := by group
theorem un (hr : ∀ b, r (star b) = star (r b)) (hs : Continuous (star : Y → Y)) {γ : B} (D : Dat r γ)
    (hp : SimpleTraceFormula.IsTwistedConjProperMod (Subgroup.centralizer {r γ}).subtype id (r γ)) (hγ : star γ * γ = 1) {Q : Set Y} (hQ : IsCompact Q) :
    ∃ F : Set B, F.Finite ∧ ∀ g : B, star (g⁻¹ * γ * g) * (g⁻¹ * γ * g) = 1 →
      (∃ x, star x * x = 1 ∧ x⁻¹ * r (g⁻¹ * γ * g) * x ∈ Q) →
      ∃ f ∈ F, ∃ g', g'⁻¹ * γ * g' = g⁻¹ * γ * g ∧ g' * star g' = f := by
  obtain ⟨C₀, hC₀, hcc⟩ := D.cc
  obtain ⟨U, hU, hfg⟩ := D.fg
  have cmB := D.cmB
  obtain ⟨Q₃, hQ₃, hP⟩ := hp Q hQ
  let f : Y × Y → Y := fun p => p.1 * p.2 * star p.2 * star p.1
  have hf : Continuous f := by
    have h1 : Continuous fun p : Y × Y => p.1 := continuous_fst
    have h2 : Continuous fun p : Y × Y => p.2 := continuous_snd
    exact ((h1.mul h2).mul (hs.comp h2)).mul (hs.comp h1)
  have sγ : star γ = γ⁻¹ := eq_inv_of_mul_eq_one_left hγ
  have h1 : ∀ a ∈ Subgroup.centralizer {γ}, star a ∈ Subgroup.centralizer {γ} := fun a ha => by
    rw [Subgroup.mem_centralizer_singleton_iff] at ha ⊢
    have e : Commute a γ := ha
    have e' := congrArg star e.inv_right.eq
    simp only [star_mul, star_inv, sγ, inv_inv] at e'
    exact e'.symm
  have h2 : ∀ a ∈ Subgroup.centralizer {γ}, ∀ b ∈ Subgroup.centralizer {γ}, star (a * b) = star a * star b :=
    fun a ha b hb => by rw [cmB a ha b hb, star_mul]
  obtain ⟨F₀, hF₀, hF⟩ := core' r _ cmB star h1 h2 U hU hfg ((hC₀.prod hQ₃).image hf)
  refine ⟨F₀, hF₀, fun g hg ⟨x, hx1, hx⟩ => ?_⟩
  have hxx : x * star x = 1 := by
    have : star x = x⁻¹ := eq_inv_of_mul_eq_one_left hx1
    rw [this, mul_inv_cancel]
  obtain ⟨t, c₃, hc₃, hy⟩ := hP (r g * x) (by
    have : (id (r g * x))⁻¹ * r γ * (r g * x) = x⁻¹ * r (g⁻¹ * γ * g) * x := by simp only [id, map_mul, map_inv]; group
    show _ ∈ Q; rw [this]; exact hx)
  have ht : Commute (t : Y) (r γ) := Subgroup.mem_centralizer_singleton_iff.1 t.2
  obtain ⟨l, c₀, hl, hc₀, hk⟩ := hcc t ht
  have hl' : l ∈ Subgroup.centralizer {γ} := Subgroup.mem_centralizer_singleton_iff.2 hl
  have hye : r g * x = r l * c₀ * c₃ := by rw [hy]; exact congrArg (· * c₃) hk
  have hh : g * star g ∈ Subgroup.centralizer {γ} := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    simp only [star_mul, star_inv, sγ, star_star] at hg
    have e : γ⁻¹ * (g * star g)⁻¹ * γ = (g * star g)⁻¹ := by
      calc _ = (star g)⁻¹ * (star g * (γ⁻¹ * (star g)⁻¹) * (g⁻¹ * γ * g)) * g⁻¹ := by group
        _ = _ := by rw [hg]; group
    have e' : γ⁻¹ * (g * star g) * γ = g * star g := by
      have := congrArg (·⁻¹) e
      simpa [mul_assoc] using this
    calc g * star g * γ = γ * (γ⁻¹ * (g * star g) * γ) := by group
      _ = _ := by rw [e']
  set a := l⁻¹ * (g * star g) * (star l)⁻¹ with ha
  have m1 : a ∈ Subgroup.centralizer {γ} := mul_mem (mul_mem (inv_mem hl') hh) (inv_mem (h1 _ hl'))
  have m2 : star a = a := by simp only [ha, star_mul, star_inv, star_star]; group
  have hrh : r (g * star g) = (r l * c₀ * c₃) * star (r l * c₀ * c₃) := by
    rw [← hye, star_mul, map_mul, hr]
    calc _ = r g * 1 * star (r g) := by group
      _ = _ := by rw [← hxx]; group
  have m3 : r a = f (c₀, c₃) := by
    simp only [ha, map_mul (r) l⁻¹, map_mul r _ (star l)⁻¹, hrh, map_inv, hr, f, star_mul]; group
  obtain ⟨f₀, hf₀, hf₀', s, hs', hσs, e⟩ := hF a m1 m2 (by
    rw [m3]; exact ⟨_, ⟨hc₀, hc₃⟩, rfl⟩)
  refine ⟨f₀, hf₀, s⁻¹ * l⁻¹ * g, ?_, ?_⟩
  · have c1 : l * s * γ = γ * (l * s) := by
      have : Commute (l * s) γ := (hl.mul_left (Subgroup.mem_centralizer_singleton_iff.1 hs'))
      exact this.eq
    calc _ = g⁻¹ * (l * s * γ) * (s⁻¹ * l⁻¹) * g := by group
      _ = _ := by rw [c1]; group
  · simp only [star_mul, star_inv, star_star, hσs]
    calc _ = s⁻¹ * a * s⁻¹ := by simp only [ha]; group
      _ = s⁻¹ * (f₀ * s * s) * s⁻¹ := by rw [← e]
      _ = s⁻¹ * (s * f₀) := by rw [cmB _ hf₀' _ hs']; group
      _ = _ := by group
end UnitaryBaseChange.Fn
end
end
