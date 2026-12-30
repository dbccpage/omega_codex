import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part25
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open ProPGrothendieck.CurveTowers.C (egD)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {Y : ProPGrothendieck.CurveTowers.A.P.Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK} {ζ : ℕ → Qb p} {W W' W'' : ValuationSubring T.KK}
  {σ σ' : RingAut T.KK} {z z' z'' : T.KK → ℂ_[p]} {N : Subfield T.KK}
theorem comp_act_comp_act (z : T.KK → ℂ_[p]) (d d' : Y.Q) : (z ∘ T.af d) ∘ T.af d' = z ∘ T.af (d * d') := by rw [map_mul]; rfl
theorem comp_act_one (z : T.KK → ℂ_[p]) : z ∘ T.af 1 = z := by rw [map_one]; rfl
theorem act_mem_ordinaryDiscRegularFunctions (d : Y.Q) {a} (h : a ∈ OrdinaryDiscRegularFunctions T x W) : T.af d a ∈ OrdinaryDiscRegularFunctions T x W := by
  obtain ⟨c, n, i⟩ := h
  have k : Subring.closure (ModelLocalRing (fx (Qb p) T.af ⊤) x W) ≤ (fx (Qb p) T.af ⊤).toSubfield.toSubring := Subring.closure_le.2 fun a ⟨_, _, _, b, m, o, e⟩ => by
    rw [← mul_div_cancel_right₀ a (b := b) (by rintro rfl; simp at o)]
    exact (fx (Qb p) T.af ⊤).div_mem e.1 m.1
  refine ⟨c, n, ?_⟩
  rw [Algebra.smul_def, ← T.lin.1 d, ← map_mul, ← Algebra.smul_def]
  exact i.map_of_comp_eq (RingHom.id _) (T.af d).toRingHom (RingHom.ext fun y => ((tower_mem_fixedField_top_iff T _).1 (k y.2) d).symm)
theorem movesPoint_mul (e : σ '' OrdinaryDiscRegularFunctions T x W = OrdinaryDiscRegularFunctions T x W') (a : MovesPointTo T x W σ z z') (b : MovesPointTo T x W' σ' z' z'') : MovesPointTo T x W (σ' * σ) z z'' :=
  let ⟨g, a1, a2⟩ := a; let ⟨g', b1, b2⟩ := b
  ⟨g' * g, fun c => (congrArg σ' (a1 c)).trans (b1 _), fun y m => (b2 _ (e.le ⟨y, m, rfl⟩)).trans (by rw [a2 y m]; exact (mul_smul g' g (z y)).symm)⟩
theorem movesPoint_inv (e : σ '' OrdinaryDiscRegularFunctions T x W = OrdinaryDiscRegularFunctions T x W') (a : MovesPointTo T x W σ z z') : MovesPointTo T x W' σ⁻¹ z' z := by
  obtain ⟨g, a1, a2⟩ := a
  refine ⟨g⁻¹, fun c => σ.symm_apply_eq.2 ((a1 _).trans (congrArg _ (g.apply_symm_apply c))).symm, fun y m => ?_⟩
  obtain ⟨y, o, rfl⟩ := e.ge m
  rw [a2 y o]
  exact (congrArg z (σ.symm_apply_apply y)).trans (inv_smul_smul g (z y)).symm
theorem movesPoint_comp_act (h : σ ∈ OrdinaryTowerAutomorphisms T v N) (d : Y.Q) (a : MovesPointTo T x W σ z z') : MovesPointTo T x W σ (z ∘ T.af d) (z' ∘ T.af d) :=
  let ⟨g, a1, a2⟩ := a
  ⟨g, a1, fun y m => (congrArg z' (DFunLike.congr_fun (h.2.1 d).eq y).symm).trans (a2 _ (act_mem_ordinaryDiscRegularFunctions d m))⟩
theorem isOrdinarySimpleZero_comp_act {O : Subgroup Y.Q} {l : O →* Multiplicative ℤ_[p]} {s} (G : Gd v D (fx _ T.af ⊤) x) (h : IsOrdinarySimpleZero T v D x ζ W s l z) {d} (m : d ∈ O) (n : IsOrdinaryDiscPoint T x W (z ∘ T.af d)) : IsOrdinarySimpleZero T v D x ζ W s l (z ∘ T.af d) := by
  obtain ⟨a, -, c, δ, e, r, f⟩ := h
  have k := derivation_act_comm T D (fun a o => (G.1.2.2.2.2 a o).1) d
  refine ⟨a, n, fun y r o => ?_, δ, e, r, fun y => ⟨(f y).1, fun o => ?_⟩⟩
  · rw [Function.comp, (tower_mem_fixedField_iff T _ _).1 o.2.1 d m]
    exact c y r o
  · rw [Function.comp, map_div₀, ← k, ← k, (tower_mem_fixedField_iff T _ _).1 o.2.1 d m, (tower_mem_fixedField_top_iff T _).1 a.2.2.1]
    exact (f y).2 o
variable (v x N W W' z z') in
def egR (O : Subgroup Y.Q) : Prop := ∃ σ ∈ OrdinaryTowerAutomorphisms T v N, ∃ κ : O, σ '' OrdinaryDiscRegularFunctions T x W = OrdinaryDiscRegularFunctions T x W' ∧ MovesPointTo T x W σ z (z' ∘ T.af κ)
theorem discPoint_relation_trans {O : Subgroup Y.Q} (a : egR v x W W' z z' N O) (b : egR v x W' W'' z' z'' N O) : egR v x W W'' z z'' N O := by
  obtain ⟨σ, s, κ, a1, a2⟩ := a
  obtain ⟨σ', s', κ', b1, b2⟩ := b
  refine ⟨σ' * σ, ⟨fun a m => (congrArg σ' (s.1 a m)).trans (s'.1 a m), fun q => (s'.2.1 q).mul_left (s.2.1 q), fun a => (s'.2.2 _).trans (s.2.2 a)⟩, κ' * κ, ?_, movesPoint_mul a1 a2 (comp_act_comp_act z'' κ' κ ▸ movesPoint_comp_act s' κ b2)⟩
  rw [← b1, ← a1, Set.image_image]
  rfl
theorem isOpen_levelSubgroup_of_continuous_comp_subtype {τ : Y.Q →* Multiplicative ℤ_[p]} (c : Continuous (τ.comp (⊤ : Subgroup _).subtype)) (b : ℕ) : IsOpen (OrdinaryCyclicTowerLevel τ b : Set Y.Q) := by
  have : IsOpen (Ideal.span {(p : ℤ_[p]) ^ b} : Set ℤ_[p]) := by
    convert IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (r := (p : ℝ) ^ (-b : ℤ)) (zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
    ext y
    rw [mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow]
    rfl
  exact this.preimage (c.comp (continuous_id.subtype_mk fun _ => trivial))
theorem exists_zmod_character_le_ker_ne_top {K : Type} [Group K] (f : K →* Y.Q) (V : OpenNormalSubgroup Y.Q) (M : Subgroup K)
    (h : V.toSubgroup.comap f ≤ M) (n : M ≠ ⊤) : ∃ l : K →* Multiplicative (ZMod p), M ≤ l.ker ∧ l.ker ≠ ⊤ := by
  obtain ⟨e, he⟩ := Y.pro V.toOpenSubgroup
  let φ := ((QuotientGroup.mk' V.toSubgroup).comp f).rangeRestrict
  have k : φ.ker ≤ M := by
    rwa [MonoidHom.ker_rangeRestrict, ← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  obtain ⟨ψ, a, b⟩ := HyperbolicCurves.gr_char (((IsPGroup.of_card (G := Y.Q ⧸ V.toSubgroup) he)).to_subgroup _) (K := M.map φ) fun o => n (by
    rw [← Subgroup.comap_map_eq_self k, o, Subgroup.comap_top])
  refine ⟨ψ.comp φ, Subgroup.map_le_iff_le_comap.1 a, fun o => b (top_unique fun x _ => ?_)⟩
  obtain ⟨y, rfl⟩ := MonoidHom.rangeRestrict_surjective _ x
  exact o.ge (Subgroup.mem_top y)
end
theorem ordinarySheetsToOrbit_of_discEquivariance (_ : ProPGrothendieck.CurveTowers.A.P.LayersAreSmooth) (_ : ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerFormExists) (_ : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscs) (_ : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscPointsLemma) (_ : ProPGrothendieck.CurveTowers.A.P.SheetsOfOneRadius) (_ : ProPGrothendieck.CurveTowers.A.P.RemovalOfPoles) (_ : ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerRootsExist) (eq : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscEquivariance)
    (_ : ProPGrothendieck.CurveTowers.A.P.C2) (c3 : ProPGrothendieck.CurveTowers.A.P.C3) : ProPGrothendieck.CurveTowers.A.P.OrdinarySheetsToOrbit := by
  intro p _ Y T v D x a1 a2 a3 xm a5 ζ O₀ gd iv hζ τ T₀ m oy lg ld t0 t1 N H P b A nr ι _ l W s U η r Z ρ R a 𝓔 cl le h1 h2 h3 h4 h5 n1 h6 ⟨E₀, e0, d0, e1, e2⟩ h8 h
  classical
  choose co wm uk sv nc hz hw using h
  choose zg ie kd X using hz
  choose ex ro hp hc cc using hw
  have C := fun j => c3 p Y T v D x a1 a2 a3 xm a5 ζ O₀ gd iv hζ τ T₀ m oy lg ld t0 t1 _ _ (co j) (wm j)
  let O : OpenSubgroup Y.Q := ⟨H.toSubgroup ⊓ OrdinaryCyclicTowerLevel τ b, H.isOpen.inter (isOpen_levelSubgroup_of_continuous_comp_subtype ld.1 b)⟩
  have Q := eq p Y T v D x a1 a2 a3 xm a5 ζ O gd iv hζ N
  obtain ⟨t, -, tk, -⟩ := oy.2.2.2.1 ⊤ fun q => ⟨q, trivial, fun a _ => by simp⟩
  let I := t.ker.copy (DistinguishedElements T v) tk.symm
  let J := I ⊓ OrdinaryCyclicTowerLevel τ b
  have pa : ∀ {j z d}, IsOrdinaryPointOver T v x (W j) z → d ∈ I → IsOrdinaryPointOver T v x (W j) (z ∘ T.af d) := fun o i => (((C _).1 _ o.1).2 o _).2 i
  have ok : ∀ d, τ d = 1 → d ∈ OrdinaryCyclicTowerLevel τ b := fun d e => Subgroup.mem_comap.2 (e ▸ one_mem _)
  have pp := (Fact.out : p.Prime)
  have fi : ∀ j, (R j).Finite := fun j => Set.finite_of_ncard_ne_zero (nc j ▸ ne_zero_of_lt n1)
  let G : _ → egD p (P.toSubgroup.comap J.subtype) (H.toSubgroup.comap J.subtype) ρ := fun j =>
    { X := {z // IsOrdinaryPointOver T v x (W j) z}
      t := fun z d => ⟨z.1 ∘ T.af d, pa z.2 d.2.1⟩
      M := fun σ z z' => MovesPointTo T x (W j) σ z z'
      r := fun z z' => r j z z'
      a := fun z => a j z
      z := fun z => IsOrdinarySimpleZero T v D x ζ (W j) (s j) l z ∧ ∃ w ∈ R j, a j z w
      R := R j
      tt := fun z d d' => Subtype.ext (comp_act_comp_act ..)
      t1 := fun z => Subtype.ext (comp_act_one _)
      me := fun σ z => let ⟨y, o, e⟩ := (kd j σ).2 _ z.2; ⟨⟨y, o⟩, e⟩
      mm := movesPoint_mul (kd j _).1
      mi := movesPoint_inv (kd j _).1
      mt := fun d => movesPoint_comp_act (zg j _) d
      rs := fun {z _} o => ((sv j _ z.2).2.2.2.2 _ o).2.1
      rt := fun {z _ _} o => ((sv j _ z.2).2.2.2.2 _ o).2.2.1 _
      rp := fun z d => (sv j _ z.2).2.2.1 d d.2
      rd := fun {z _} d o => ((sv j _ z.2).2.2.2.2 _ o).2.2.2.2.1 d d.2.1
      rm := fun {σ z _ y y'} o => ((sv j _ z.2).2.2.2.2 _ o).2.2.2.2.2 _ (zg j σ) (kd j σ) _ _ y.2 y'.2
      am := fun {σ _ _ y} m o => (hp j _ m _ o).2.2.2.1 σ _ y.2
      ar := fun m o o' => let ⟨κ, k, e⟩ := ((hp j _ m _ o).2.1 _ m _ o').1 rfl; ⟨⟨κ, k⟩, e⟩
      ro := fun w' m => ro j _ m w'
      zm := fun {σ z y} ⟨o, w, m, i⟩ ⟨g, u⟩ => ⟨(((Q _ _ g _ (zg j σ) (co j) u.1).2 _ _ _ (co j) (kd j σ).1 z.2.1).2 _ ⟨g, u⟩ y.2.1.1).2.1 l cl o,
        _, (ro j w m _).2 ⟨σ, rfl⟩, (hp j w m _ i).2.2.2.1 σ _ y.2 ⟨g, u⟩⟩
      zt := fun {z d} ⟨o, w, m', i⟩ m => ⟨isOrdinarySimpleZero_comp_act gd o ⟨m, d.2.2⟩ (pa z.2 d.2.1).1, w, m', (hp j w m' _ i).2.2.1 d d.2⟩
      za := fun o => o.2
      zu := fun {z y} ⟨o, w, m, u⟩ ⟨o', _⟩ e => by
        obtain ⟨_, -, -, -, f⟩ := (hp j _ m _ u).2.2.2.2
        obtain ⟨d, k, e⟩ := ((((C j).2 b (uk j).1).2 _ (uk j)).2.2.2.2.1 _ _ y.2 z.2).2 ((f _ e o').trans (f _ ((sv j _ z.2).1 _ z.2 fun _ _ => rfl) o).symm)
        exact ⟨⟨d, k⟩, 1, fun _ => rfl, fun a m => (e a m).symm.trans (one_smul _ _).symm⟩
      fi := fi j
      nt := (Set.one_lt_ncard_iff_nontrivial_and_finite.1 (nc j ▸ n1)).1
      cl := fun ε f1 f2 ⟨d, f3⟩ w m w' m' n => by
        have k : ∀ d : J, Function.extend Subtype.val ε 0 d.1 = ε d := Subtype.val_injective.extend_apply _ _
        obtain ⟨σ, s1, s2⟩ := hc j w m (Function.extend Subtype.val ε 0) (fun d o => ⟨fun i => (k ⟨d, o⟩).trans (f1 _ i), fun d' o' => by
          rw [k ⟨d, o⟩, k ⟨d', o'⟩, ← f2, ← k]; rfl⟩) ⟨d, d.2, k d ▸ f3⟩ w' m' n
        exact ⟨σ, s1, fun z z' κ κ' o o' ⟨y, u⟩ ⟨y', u'⟩ => k κ ▸ k κ' ▸ s2 _ _ _ _ o o' ⟨κ.2, _, y.2, u⟩ ⟨κ'.2, _, y'.2, u'⟩⟩ }
  have ch : ∀ S : Subgroup J, _ ≤ S → S ≠ ⊤ → ∃ l : J →* Multiplicative (ZMod p), S ≤ l.ker ∧ l.ker ≠ ⊤ := fun S o n => exists_zmod_character_le_ker_ne_top J.subtype P S o n
  have tr0 : ∀ k (z y : (G k).X), (G k).z z → (G k).z y → egR v x (W k) (W k) z.1 y.1 N O.toSubgroup := fun k z y o o' => by
    obtain ⟨σ, d, u, f⟩ := ProPGrothendieck.CurveTowers.C.egD.tr ch o o'
    exact ⟨σ, zg k σ, ⟨d, le u, d.2.2⟩, (kd k σ).1, f⟩
  have tr : ∀ j k (z : (G j).X) (y : (G k).X), (G j).z z → (G k).z y → egR v x (W j) (W k) z.1 y.1 N O.toSubgroup := fun j k z y o o' => by
    obtain ⟨Φ, f1, f2, u, u', w, m, w', m', κ, f3, f4, f5, f6, f7, f8⟩ := h5 j k
    exact discPoint_relation_trans (tr0 j z ⟨u, (hp j w m _ f4).1⟩ o ⟨f6, w, m, f4⟩) (discPoint_relation_trans ⟨Φ, f1, ⟨κ, f3⟩, f2, f8⟩ (tr0 k ⟨u', (hp k w' m' _ f5).1⟩ y ⟨f7, w', m', f5⟩ o'))
  have rp : ∀ c : Y.Q ⧸ O.toSubgroup, ∃ (n : Fin (p ^ b)) (κ : J), c = (T₀ ^ n.1 * κ : Y.Q) := fun c => by
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective c
    let n := (τ q).toAdd.appr b
    obtain ⟨o, o1, o2⟩ := h1 (q⁻¹ * T₀ ^ n)
    have o3 : τ o = 1 := o1.2
    refine ⟨⟨n, PadicInt.appr_lt ..⟩, ⟨_, I.inv_mem o2, ?_⟩, QuotientGroup.eq.2 ?_⟩
    · show (τ _).toAdd ∈ Ideal.span _
      convert PadicInt.appr_spec b (τ q).toAdd using 1
      simp [o3, t1, n]
      ring
    · have : o ∈ O := ⟨o1.1, ok _ o3⟩
      simpa [mul_assoc] using this
  choose n' κ' rp using rp
  let B := Fin nr × J ⧸ H.toSubgroup.comap J.subtype
  let n : B → Fin nr := Prod.fst
  let κ : B → J := fun c => c.2.out
  have : Finite (J ⧸ H.toSubgroup.comap J.subtype) := have : H.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient; inferInstanceAs (Finite (J ⧸ H.toSubgroup.subgroupOf J))
  have ix : O.toSubgroup.index ≤ p ^ b * Nat.card (J ⧸ H.toSubgroup.comap J.subtype) := by
    have := Nat.card_le_card_of_injective (fun c => (n' c, (κ' c : J ⧸ H.toSubgroup.comap J.subtype))) fun c c' e => by
      rw [rp c, rp c', show n' c = n' c' from congrArg Prod.fst e, QuotientGroup.eq.2]
      have : ((κ' c)⁻¹ * κ' c').1 ∈ O := ⟨(QuotientGroup.eq (s := H.toSubgroup.comap J.subtype) (a := κ' c) (b := κ' c')).1 (congrArg Prod.snd e), ((κ' c)⁻¹ * κ' c').2.2⟩
      simpa [mul_assoc] using this
    rwa [Nat.card_prod, Nat.card_fin] at this
  have β : ∀ j, Fin nr ≃ R j := fun j => have := (fi j).to_subtype; (Finite.equivFinOfCardEq (nc j)).symm
  have : ∀ j (w : R j), ∃ u : (G j).X, ∀ κ, ∃ z, (G j).r z ((G j).t u κ) ∧ (G j).a z w ∧ (G j).z z := fun j w => by
    obtain ⟨u, o⟩ := ex j _ w.2
    refine ⟨⟨u, (hp j _ w.2 _ o).1⟩, fun κ => ?_⟩
    obtain ⟨z, z1, z2, z3, -⟩ := (hp j _ w.2 _ ((hp j _ w.2 _ o).2.2.1 κ κ.2)).2.2.2.2
    exact ⟨⟨z, (hp j _ w.2 _ z2).1⟩, (G j).rs z1, z2, z3, _, w.2, z2⟩
  choose u z z1 z2 z3 using this
  let F : Set (J → ℤ_[p]) := {f | ∃ E, OrdinarySubgroupMapCondition O.toSubgroup E ∧ f = fun d => E d.1}
  have le' := Subgroup.comap_mono (f := J.subtype) le
  have hF : ∀ E ∈ F, ∀ c ∈ H.toSubgroup.comap J.subtype, ∀ d ∈ H.toSubgroup.comap J.subtype, E (c * d) = E c + E d := by
    rintro _ ⟨E, e, rfl⟩ c o d o'
    exact e.2 _ ⟨o, c.2.2⟩ _ ⟨o', d.2.2⟩
  have hq : ∀ d : J, d ^ p ^ A ∈ H.toSubgroup.comap J.subtype := fun d => h3 d
  have k1 : ∀ E ∈ 𝓔, (fun d : J => E d.1) ∈ F := fun E e => ⟨E, ⟨(h6 E e).1.1.mono fun _ o => o.2, fun c o d o' => (h6 E e).1.2 c o.2 d o'.2⟩, rfl⟩
  have k2 : ∀ E ∈ 𝓔, ∀ c d : J, E (c * d).1 = E c + E d := fun E e c d => (h6 E e).1.2 _ c.2.2 _ d.2.2
  have k3 : ∀ E ∈ 𝓔, ∀ d ∈ P.toSubgroup.comap J.subtype, (p : ℤ_[p]) ^ (A + 2) ∣ E d.1 := fun E e d o => (h6 E e).2 _ o d.2.2
  have dp : ∀ c j c' k, (c, j) ≠ (c', k) → ProPGrothendieck.CurveTowers.C.egD.CurveAuxiliaryCondition (z j (β j (n c)) (κ c)) (z k (β k (n c')) (κ c')) F := fun c j c' k ne => by
    obtain rfl | jk := eq_or_ne k j
    · obtain e | e := eq_or_ne (n c') (n c)
      · obtain ⟨γ, g1, g2, g3⟩ := h2 _ ((κ c)⁻¹ * κ c').2
        obtain ⟨E, i, o, o1, o2, o3, o4, o5⟩ := h8 γ⁻¹ (I.inv_mem g1) (by rw [map_inv, g2, inv_one]) fun o => ne (by
          have : ((κ c)⁻¹ * κ c').1 ∈ H.toSubgroup := by simpa using H.toSubgroup.inv_mem (H.toSubgroup.mul_mem (le g3) o)
          rw [show c = c' from Prod.ext e.symm ((Quotient.out_eq _).symm.trans (((QuotientGroup.eq (s := H.toSubgroup.comap J.subtype) (a := κ c) (b := κ c')).2 this).trans (Quotient.out_eq _)))])
        rw [inv_inv] at o4
        rw [e]
        exact ProPGrothendieck.CurveTowers.C.egD.db le' hF (z3 ..) ⟨E, o2, rfl⟩ ch (z3 ..) (γ := ⟨γ, g1, ok _ g2⟩) (o := ⟨o, o1⟩) (z1 ..) (z1 ..) g3 (H.toSubgroup.normalCore_le o3)
          (show γ⁻¹ * o * γ ∈ H by simpa using o3 γ⁻¹) (fun d m => o5 _ m d.2.2) o4
      exact ProPGrothendieck.CurveTowers.C.egD.da le' hF (z3 ..) (k1 _ e0) hq (k2 _ e0) (k3 _ e0) ⟨⟨d0, e1⟩, e2⟩ (z3 ..) (β k _).2 (β k _).2 (fun o => e ((β k).injective (Subtype.ext o))) (z2 ..) (z2 ..)
    by_cases st : ∀ σ, ρ σ (β j (n c)) = β j (n c) ↔ ρ σ (β k (n c')) = β k (n c')
    · obtain ⟨E, e, σ₀, σ, s1, s2⟩ := cc j _ (β j (n c)).2 k jk _ (β k (n c')).2 st
      refine ProPGrothendieck.CurveTowers.C.egD.dc (s := σ₀) le' hF (z3 ..) (z3 ..) (k1 _ e) hq (k2 _ e) (k3 _ e) (β j _).2 (β k _).2 (z2 ..) (z2 ..) s1 ?_
      rintro y y' μ ν μ' ν' b1 b2 ⟨y1, b3⟩ ⟨y2, b4⟩ ⟨y3, b5⟩ ⟨y4, b6⟩
      refine s2 ![y.1, (z j (β j (n c)) (κ c)).1, y'.1, (z k (β k (n c')) (κ c')).1] ![μ, ν, μ', ν'] fun i => ?_
      fin_cases i
      exacts [⟨b1, μ.2, _, y1.2, b3⟩, ⟨z2 .., ν.2, _, y2.2, b4⟩, ⟨b2, μ'.2, _, y3.2, b5⟩, ⟨z2 .., ν'.2, _, y4.2, b6⟩]
    obtain ⟨σ, st⟩ := not_forall.1 st
    by_cases f : ρ σ (β j (n c)) = β j (n c)
    · exact ProPGrothendieck.CurveTowers.C.egD.dd le' hF (z3 ..) (z3 ..) (k1 _ e0) hq (k2 _ e0) (k3 _ e0) ⟨⟨d0, e1⟩, e2⟩ (β j _).2 (β k _).2 (z2 ..) (z2 ..) f (fun o => st (iff_of_true f o)) fun σ => X k σ j
    · exact (ProPGrothendieck.CurveTowers.C.egD.dd le' hF (z3 ..) (z3 ..) (k1 _ e0) hq (k2 _ e0) (k3 _ e0) ⟨⟨d0, e1⟩, e2⟩ (β k _).2 (β j _).2 (z2 ..) (z2 ..) (by tauto) f fun σ => X j σ k).symm
  obtain ⟨f⟩ : Nonempty (Fin (Y.nn O.toSubgroup) ↪ B × ι) := by
    have := Fintype.ofFinite (B × ι)
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_prod, Nat.card_fin]
    refine Nat.le_of_mul_le_mul_right (h4.le.trans ((Nat.mul_le_mul_left _ ix).trans_eq (by ring))) (pow_pos pp.pos b)
  refine ⟨cl, fun i => W (f i).2, fun i => s (f i).2, fun i => (z _ (β (f i).2 (n (f i).1)) (κ (f i).1)).1, fun i => ⟨(z3 ..).1, fun k => ⟨tr _ _ _ _ (z3 ..) (z3 ..), fun ne => ?_⟩⟩⟩
  obtain ⟨σ, c, c1, _, ⟨E, e, rfl⟩, c2⟩ := ProPGrothendieck.CurveTowers.C.egD.all le' hF (pow_ne_zero A pp.ne_zero) hq (D := fun i => G (f i).2) (x := fun i => z _ (β (f i).2 (n (f i).1)) (κ (f i).1)) (fun _ => z3 ..) ne
    (dp _ _ _ _ (f.injective.ne ne))
  exact ⟨σ, zg (f i).2 σ, ie (f i).2 σ, fun u => ⟨c u, (c1 u).1, (c u).2.2⟩, fun u => ⟨(kd _ σ).1, (c1 u).2⟩, .mk' (fun d => ofAdd (E d)) fun c d => e.2 _ c.2 _ d.2, e.1.domRestrict, c2⟩
end ProPGrothendieck.CurveTowers.A.P
