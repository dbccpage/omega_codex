import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part25

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.L
open ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open ProPGrothendieck.CurveTowers.T.L hiding IsCircleCoordinate ForAllCyclicTowersWithFamily GenusOneLevelParameterLemma D5 D8 GenusOneCoreLemma C2 LocalSheetsToOrbit LocalDiscAuxiliaryLemma TM
open ProPGrothendieck.CurveTowers.C (egD)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} {J Z A : Type} [Group J] [Group Z] {P H H' : Subgroup J} {ρ : Z →* Equiv.Perm A}
abbrev t1_sh (D : egD p P H ρ) (h : H' ≤ H) : egD p P H' ρ := {D with zt := fun a b => D.zt a (h b)}
theorem t1_all {I : Type} [Finite I] {H : I → Subgroup J} (le : ∀ i, P ≤ H i) {q : ℕ} (q0 : q ≠ 0) (hq : ∀ i d, d ^ q ∈ H i) {D : ∀ i, egD p P (H i) ρ} {x : ∀ i, (D i).X} (z : ∀ i, (D i).z (x i)) {i k : I} (n : i ≠ k) {σ κ κ'}
    (a : κ ∈ H i) (b : κ' ∈ H k) (c : (D i).M σ (x i) ((D i).t (x i) κ)) (d : (D k).M σ (x k) ((D k).t (x k) κ')) : ∃ m ≠ 0, ∃ c : I → J, (∀ u, c u ∈ H u ∧ (D u).M (σ ^ m) (x u) ((D u).t (x u) (c u))) ∧ c i = κ ^ m ∧ c k = κ' ^ m := by
  classical
  have := Fintype.ofFinite I
  choose m m0 l l1 l2 using fun u => egD.pw (le u) q0 (hq u) (z u) σ
  have : ∀ u, ∃ c, (c ∈ H u ∧ (D u).M (σ ^ ∏ u, m u) (x u) ((D u).t (x u) c)) ∧ (u = i → c = κ ^ ∏ u, m u) ∧ (u = k → c = κ' ^ ∏ u, m u) := fun u => by
    obtain rfl | g := eq_or_ne u i
    · exact ⟨_, ⟨pow_mem a _, egD.f_pow c _⟩, fun _ => rfl, (absurd · n)⟩
    obtain rfl | g' := eq_or_ne u k
    · exact ⟨_, ⟨pow_mem b _, egD.f_pow d _⟩, (absurd · g), fun _ => rfl⟩
    obtain ⟨o, s⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ u)
    exact ⟨_, ⟨pow_mem (l1 u) o, by rw [s, pow_mul]; exact egD.f_pow (l2 u) o⟩, (absurd · g), (absurd · g')⟩
  choose c c1 c2 c3 using this
  exact ⟨_, Finset.prod_ne_zero_iff.2 fun u _ => m0 u, c, c1, c2 i rfl, c3 k rfl⟩
end
theorem conj_mem_inertia_moves_point {p : ℕ} [Fact p.Prime] {Y : T.L.Su p} {T : LocalGaloisTower (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D s W W' σ φ c z z' N d} (k : CurveTowers.T.L.IsUnbranchedDiscParameter₂ T v D W s) (n : ActsOnGroupBy T v N φ c) (e : φ '' LocalDiscRegularFunctions T W = LocalDiscRegularFunctions T W') (a : σ ∈ LocalTowerAutomorphisms T v N) (i : LocalAutomorphismCondition T v σ)
    (b : σ '' LocalDiscRegularFunctions T W = LocalDiscRegularFunctions T W) (m : MovesLocalPointTo T W φ z z') (o : MovesLocalPointTo T W σ z (z ∘ T.af d)) : φ * σ * φ⁻¹ ∈ LocalTowerAutomorphisms T v N ∧ LocalAutomorphismCondition T v (φ * σ * φ⁻¹) ∧ ⇑(φ * σ * φ⁻¹) '' LocalDiscRegularFunctions T W' = LocalDiscRegularFunctions T W' ∧ MovesLocalPointTo T W' (φ * σ * φ⁻¹) z' (z' ∘ T.af (c d)) := by
  obtain ⟨-, n1, n2, n3, n4, g, n5⟩ := n
  have u (y) : (φ * σ * φ⁻¹) (φ y) = φ (σ y) := congrArg (φ <| σ ·) (φ.symm_apply_apply y)
  have e' : ⇑φ⁻¹ '' LocalDiscRegularFunctions T W' = LocalDiscRegularFunctions T W := by rw [← e]; exact φ.toEquiv.symm_image_image _
  refine ⟨⟨⟨n4 σ a.1.1, fun y j h => by rw [← n3 y j h, u, a.1.2 y j h]⟩, c.surjective.forall.2 fun q => ?_, φ.surjective.forall.2 fun y => by rw [u, n2, n2, a.2.2]⟩, g.surjective.forall.2 fun y h => ?_, ?_,
    discPoint_moves_mul e' (discPoint_moves_inv e m) (discPoint_moves_mul b o (m.imp fun _ h => ⟨h.1, fun y j => (congrArg z' (DFunLike.congr_fun (n1 d) y).symm).trans (h.2 _ (action_mem_localDiscRegularFunctions k d j))⟩))⟩
  · rw [← mul_inv_eq_of_eq_mul (n1 q)]; exact (a.2.1 q).conj φ
  · rw [← n5, u, ← map_sub, n2]; exact i y ((isom_bar g y).symm.trans_le h)
  rw [← e, Set.image_image, funext u, ← Set.image_image φ σ, b]
theorem sheetsToSingleOrbit_of (eq : LocalDiscEquivariance) (c3 : C3) (en : NormalisingMapsMoveZeros) : SheetsToSingleOrbit := by
  intro p _ Y T v D x ζ O₀ a1 a2 gd a5 iv hin hζ ϱ τ T₀ m r1 r2 r3 m1 m2 ld t1 N ι _ j₀ H P b A nr n₀ l φ 𝒸 W s U η r Z ρ R a 𝓔 𝓖 Bs eg sB cl h2 h3 h4 h1 h5 n1 h6 ⟨E₀, e0, d0, e1, e2⟩ h8 h
  choose cl le using cl
  choose nm im u1 u4 using h1
  choose u1 u2 u3 using u1
  classical
  choose co wm uk sv nc hz hw using h
  choose zg ie kd X using hz
  choose ex ro hp hc cc using hw
  have C := fun j => c3 p Y T v D x ζ O₀ a1 a2 gd a5 iv hin hζ ϱ τ T₀ m r1 r2 r3 m1 m2 ld t1 _ _ (co j) (wm j)
  let O (j) : OpenSubgroup Y.Q := ⟨(H j).toSubgroup ⊓ CyclicTowerLevel₂ τ b, (H j).isOpen.inter (isOpen_level_subgroup_of_continuous ld.1 b)⟩
  have Q := fun j => eq p Y T v D x ζ (O j) a1 a2 gd a5 iv hin hζ N
  let I := (⊤ : Subgroup Y.Q).copy (LocalGroupSubset T v) (Set.eq_univ_of_forall hin)
  let J := I ⊓ CyclicTowerLevel₂ τ b
  have pa : ∀ {j z d}, IsPointOverUnramifiedTower T v (W j) z → d ∈ I → IsPointOverUnramifiedTower T v (W j) (z ∘ T.af d) := fun o i => (((C _).1 _ o.1).2 o _).2 i
  have ok : ∀ d, τ d = 1 → d ∈ CyclicTowerLevel₂ τ b := fun d e => Subgroup.mem_comap.2 (e ▸ one_mem _)
  have pp := (Fact.out : p.Prime)
  have fi : ∀ j, (R j).Finite := fun j => Set.finite_of_ncard_ne_zero (nc j ▸ ne_zero_of_lt n1)
  let G : ∀ j, egD p (P.toSubgroup.comap J.subtype) ((H j).toSubgroup.comap J.subtype) ρ := fun j =>
    { X := {z // IsPointOverUnramifiedTower T v (W j) z}
      t := fun z d => ⟨z.1 ∘ T.af d, pa z.2 d.2.1⟩
      M := fun σ z z' => MovesLocalPointTo T (W j) σ z z'
      r := fun z z' => r j z z'
      a := fun z => a j z
      z := fun z => IsLocalSimpleZero T v D ζ (W j) (s j) (l j) z ∧ ∃ w ∈ R j, a j z w
      R := R j
      tt := fun z d d' => Subtype.ext (comp_action_comp_action ..)
      t1 := fun z => Subtype.ext (comp_action_one _)
      me := fun σ z => let ⟨y, o, e⟩ := (kd j σ).2 _ z.2; ⟨⟨y, o⟩, e⟩
      mm := discPoint_moves_mul (kd j _).1
      mi := discPoint_moves_inv (kd j _).1
      mt := fun d => discPoint_moves_comp_action (co j) (zg j _) d
      rs := fun {z _} o => ((sv j _ z.2).2.2.2.2 _ o).2.1
      rt := fun {z _ _} o => ((sv j _ z.2).2.2.2.2 _ o).2.2.1 _
      rp := fun z d => (sv j _ z.2).2.2.1 d d.2
      rd := fun {z _} d o => ((sv j _ z.2).2.2.2.2 _ o).2.2.2.2.1 d d.2.1
      rm := fun {σ z _ y y'} o => ((sv j _ z.2).2.2.2.2 _ o).2.2.2.2.2 _ (zg j σ) (kd j σ) _ _ y.2 y'.2
      am := fun {σ _ _ y} m o => (hp j _ m _ o).2.2.2.1 σ _ y.2
      ar := fun m o o' => let ⟨κ, k, e⟩ := ((hp j _ m _ o).2.1 _ m _ o').1 rfl; ⟨⟨κ, k⟩, e⟩
      ro := fun w' m => ro j _ m w'
      zm := fun {σ z y} ⟨o, w, m, i⟩ ⟨g, u⟩ => ⟨(((Q j _ _ g _ (zg j σ) (co j) u.1).2 _ _ _ (co j) (kd j σ).1 z.2.1).2 _ ⟨g, u⟩ y.2.1.1).2.1 _ (cl j) o,
        _, (ro j w m _).2 ⟨σ, rfl⟩, (hp j w m _ i).2.2.2.1 σ _ y.2 ⟨g, u⟩⟩
      zt := fun {z d} ⟨o, w, m', i⟩ m => ⟨isLocalSimpleZero_comp_action gd o ⟨m, d.2.2⟩ (pa z.2 d.2.1).1, w, m', (hp j w m' _ i).2.2.1 d d.2⟩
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
  have ch : ∀ S : Subgroup J, _ ≤ S → S ≠ ⊤ → ∃ l : J →* Multiplicative (ZMod p), S ≤ l.ker ∧ l.ker ≠ ⊤ := fun S o n => exists_nontrivial_zmod_character_le_ker J.subtype P S o n
  have tr0 : ∀ k (z y : (G k).X), (G k).z z → (G k).z y → egR v (W k) (W k) z.1 y.1 N (O k).toSubgroup := fun k z y o o' => by
    obtain ⟨σ, d, u, f⟩ := ProPGrothendieck.CurveTowers.C.egD.tr ch o o'
    exact ⟨σ, zg k σ, ⟨d, le k u, d.2.2⟩, (kd k σ).1, f⟩
  have oc (j d) : 𝒸 j d ∈ CyclicTowerLevel₂ τ b ↔ d ∈ CyclicTowerLevel₂ τ b := by rw [CyclicTowerLevel₂, Subgroup.mem_comap, Subgroup.mem_comap, u1]
  have rp : ∀ c : Y.Q ⧸ (O j₀).toSubgroup, ∃ (n : Fin (p ^ b)) (κ : J), c = (T₀ ^ n.1 * κ : Y.Q) := fun c => by
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective c
    let n := (τ q).toAdd.appr b
    obtain ⟨o, o1, o2⟩ : ∃ o ∈ (H j₀).toSubgroup ⊓ τ.ker, o⁻¹ * (q⁻¹ * T₀ ^ n) ∈ LocalGroupSubset T v := ⟨1, one_mem _, hin _⟩
    have o3 : τ o = 1 := o1.2
    refine ⟨⟨n, PadicInt.appr_lt ..⟩, ⟨_, I.inv_mem o2, ?_⟩, QuotientGroup.eq.2 ?_⟩
    · show (τ _).toAdd ∈ Ideal.span _
      convert PadicInt.appr_spec b (τ q).toAdd using 1
      simp [o3, t1, n]
      ring
    · have : o ∈ O j₀ := ⟨o1.1, ok _ o3⟩
      simpa [mul_assoc] using this
  choose n' κ' rp using rp
  let B := Fin nr × J ⧸ (H j₀).toSubgroup.comap J.subtype
  let n : B → Fin nr := Prod.fst
  let ci (j) (d : J) : J := ⟨(𝒸 j).symm d, hin _, (oc j _).1 (by simpa using d.2.2)⟩
  let κ (j) : B → J := fun c => ci j c.2.out
  have : Finite (J ⧸ (H j₀).toSubgroup.comap J.subtype) := have : (H j₀).toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient; inferInstanceAs (Finite (J ⧸ (H j₀).toSubgroup.subgroupOf J))
  have ix : (O j₀).toSubgroup.index ≤ p ^ b * Nat.card (J ⧸ (H j₀).toSubgroup.comap J.subtype) := by
    have := Nat.card_le_card_of_injective (fun c => (n' c, (κ' c : J ⧸ (H j₀).toSubgroup.comap J.subtype))) fun c c' e => by
      rw [rp c, rp c', show n' c = n' c' from congrArg Prod.fst e, QuotientGroup.eq.2]
      have : ((κ' c)⁻¹ * κ' c').1 ∈ O j₀ := ⟨(QuotientGroup.eq (s := (H j₀).toSubgroup.comap J.subtype) (a := κ' c) (b := κ' c')).1 (congrArg Prod.snd e), ((κ' c)⁻¹ * κ' c').2.2⟩
      simpa [mul_assoc] using this
    rwa [Nat.card_prod, Nat.card_fin] at this
  have β : ∀ j, Fin nr ≃ R j := fun j => have := (fi j).to_subtype; (Finite.equivFinOfCardEq (nc j)).symm
  have : ∀ j (w : R j), ∃ u : (G j).X, ∀ κ, ∃ z, (G j).r z ((G j).t u κ) ∧ (G j).a z w ∧ (G j).z z := fun j w => by
    obtain ⟨u, o⟩ := ex j _ w.2
    refine ⟨⟨u, (hp j _ w.2 _ o).1⟩, fun κ => ?_⟩
    obtain ⟨z, z1, z2, z3, -⟩ := (hp j _ w.2 _ ((hp j _ w.2 _ o).2.2.1 κ κ.2)).2.2.2.2
    exact ⟨⟨z, (hp j _ w.2 _ z2).1⟩, (G j).rs z1, z2, z3, _, w.2, z2⟩
  choose u z z1 z2 z3 using this
  let F : Set (J → ℤ_[p]) := {f | ∃ E ∈ 𝓔, f = fun d => E d.1}
  let L := ⨅ j, (H j).toSubgroup.comap J.subtype
  have le₀ := fun j => Subgroup.comap_mono (f := J.subtype) (le j)
  have le' : _ ≤ L := le_iInf le₀
  let G' (j) := t1_sh (G j) (iInf_le _ j : L ≤ _)
  have hF : ∀ E ∈ F, ∀ c ∈ L, ∀ d ∈ L, E (c * d) = E c + E d := by
    rintro _ ⟨E, e, rfl⟩ c - d -
    exact (h6 E e).1.2 _ c.2.2 _ d.2.2
  have hq : ∀ d : J, d ^ p ^ A ∈ L := fun d => Subgroup.mem_iInf.2 fun j => h3 j d
  have k1 : ∀ E ∈ 𝓔, (fun d : J => E d.1) ∈ F := fun E e => ⟨E, e, rfl⟩
  have ad (j E) (e : LocalSubgroupMapCondition (O j₀).toSubgroup E) : ∀ c ∈ (H j).toSubgroup.comap J.subtype, ∀ d ∈ (H j).toSubgroup.comap J.subtype, E (𝒸 j (c * d).1) = E (𝒸 j c.1) + E (𝒸 j d.1) := fun c o d o' =>
    (congrArg E (map_mul (𝒸 j) c.1 d.1)).trans (e.2 _ ⟨(u2 j _).2 o, (oc j _).2 c.2.2⟩ _ ⟨(u2 j _).2 o', (oc j _).2 d.2.2⟩)
  let Dq (j k) (y : (G j).X) (y' : (G k).X) := ∃ σ, ∃ μ : J, μ.1 ∈ H j ∧ ∃ ν : J, ν.1 ∈ H k ∧ (G j).M σ y ((G j).t y μ) ∧ (G k).M σ y' ((G k).t y' ν) ∧ ∃ E ∈ 𝓖, LocalSubgroupMapCondition (O j₀).toSubgroup E ∧ E (𝒸 j μ) ≠ E (𝒸 k ν)
  have dq {j k y y'} (o : egD.CurveAuxiliaryCondition (D := G' j) (D' := G' k) y y' F) : Dq j k y y' := by
    obtain ⟨σ, μ, b1, ν, b2, b3, b4, _, ⟨E, e, rfl⟩, b5⟩ := o
    exact ⟨σ, μ, Subgroup.mem_iInf.1 b1 j, ν, Subgroup.mem_iInf.1 b2 k, b3, b4, E, eg e, ⟨(h6 E e).1.1.mono fun _ o => o.2, fun c o d o' => (h6 E e).1.2 c o.2 d o'.2⟩, by rwa [u3 j _ E e μ.2.2, u3 k _ E e ν.2.2]⟩
  have k2 : ∀ E ∈ 𝓔, ∀ c d : J, E (c * d).1 = E c + E d := fun E e c d => (h6 E e).1.2 _ c.2.2 _ d.2.2
  have k3 : ∀ E ∈ 𝓔, ∀ d ∈ P.toSubgroup.comap J.subtype, (p : ℤ_[p]) ^ (A + 2) ∣ E d.1 := fun E e d o => (h6 E e).2 _ o d.2.2
  have dp : ∀ c j c' k, (c, j) ≠ (c', k) → Dq j k (z j (β j (n c)) (κ j c)) (z k (β k (n c')) (κ k c')) := fun c j c' k ne => by
    obtain rfl | jk := eq_or_ne k j
    · obtain e | e := eq_or_ne (n c') (n c)
      · obtain ⟨γ, g1, g2, g3⟩ := h2 _ ((κ k c)⁻¹ * κ k c').2
        obtain ⟨E, eG, i, o, o1, o2, o3, o4, o5⟩ := h8 (𝒸 k γ⁻¹) (by rw [u1, map_inv, g2, inv_one]) fun o => ne (by
          have : ((κ k c)⁻¹ * κ k c').1 ∈ H k := by simpa using inv_mem (mul_mem (show _ ∈ H k from le k g3) ((u2 k _).1 o))
          replace : (c.2.out⁻¹ * c'.2.out).1 ∈ H j₀ := by simpa [κ, ci] using (u2 k _).2 this
          rw [show c = c' from Prod.ext e.symm ((Quotient.out_eq _).symm.trans (((QuotientGroup.eq (s := (H j₀).toSubgroup.comap J.subtype) (a := c.2.out) (b := c'.2.out)).2 this).trans (Quotient.out_eq _)))])
        rw [e]
        obtain ⟨σ, μ, b1, ν, b2, b3, b4, _, rfl, b5⟩ := egD.db (F := {fun d => E (𝒸 k d.1)}) (le₀ k) (by rintro _ rfl; exact ad k E o2) (z3 ..) rfl ch (z3 ..) (γ := ⟨γ, g1, ok _ g2⟩) (o := ci k ⟨o, o1⟩) (z1 ..) (z1 ..) g3
          ((u2 k _).1 (by simpa [ci] using (H j₀).toSubgroup.normalCore_le o3)) ((u2 k _).1 (by simpa [ci] using o3 (𝒸 k γ⁻¹))) (fun d m => o5 k _ m d.2.2) (by simpa [ci] using o4)
        exact ⟨σ, μ, b1, ν, b2, b3, b4, E, eG, o2, b5⟩
      exact dq <| egD.da (D := G' k) le' hF (z3 ..) (k1 _ e0) hq (k2 _ e0) (k3 _ e0) ⟨⟨d0, e1⟩, e2⟩ (z3 ..) (β k _).2 (β k _).2 (fun o => e ((β k).injective (Subtype.ext o))) (z2 ..) (z2 ..)
    by_cases st : ∀ σ, ρ σ (β j (n c)) = β j (n c) ↔ ρ σ (β k (n c')) = β k (n c')
    · obtain ⟨E, e, σ₀, σ, s1, s2⟩ := cc j _ (β j (n c)).2 k jk _ (β k (n c')).2 st
      refine dq <| egD.dc (D := G' j) (D' := G' k) (s := σ₀) le' hF (z3 ..) (z3 ..) (k1 _ e) hq (k2 _ e) (k3 _ e) (β j _).2 (β k _).2 (z2 ..) (z2 ..) s1 ?_
      rintro y y' μ ν μ' ν' b1 b2 ⟨y1, b3⟩ ⟨y2, b4⟩ ⟨y3, b5⟩ ⟨y4, b6⟩
      refine s2 ![y.1, (z j (β j (n c)) (κ j c)).1, y'.1, (z k (β k (n c')) (κ k c')).1] ![μ, ν, μ', ν'] fun i => ?_
      fin_cases i
      exacts [⟨b1, μ.2, _, y1.2, b3⟩, ⟨z2 .., ν.2, _, y2.2, b4⟩, ⟨b2, μ'.2, _, y3.2, b5⟩, ⟨z2 .., ν'.2, _, y4.2, b6⟩]
    obtain ⟨σ, st⟩ := not_forall.1 st
    by_cases f : ρ σ (β j (n c)) = β j (n c)
    · exact dq <| egD.dd (D := G' j) (D' := G' k) le' hF (z3 ..) (z3 ..) (k1 _ e0) hq (k2 _ e0) (k3 _ e0) ⟨⟨d0, e1⟩, e2⟩ (β j _).2 (β k _).2 (z2 ..) (z2 ..) f (fun o => st (iff_of_true f o)) fun σ => X k σ j
    · exact dq (egD.dd (D := G' k) (D' := G' j) le' hF (z3 ..) (z3 ..) (k1 _ e0) hq (k2 _ e0) (k3 _ e0) ⟨⟨d0, e1⟩, e2⟩ (β k _).2 (β j _).2 (z2 ..) (z2 ..) (by tauto) f fun σ => X j σ k).symm
  obtain ⟨f⟩ : Nonempty (Fin n₀ ↪ B × ι) := by
    have := Fintype.ofFinite (B × ι)
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_prod, Nat.card_fin]
    refine Nat.le_of_mul_le_mul_right (h4.trans ((Nat.mul_le_mul_left _ ix).trans_eq (by ring))) (pow_pos pp.pos b)
  have this (j) (y : (G j).X) (o : (G j).z y) : ∃ y' : (G j₀).X, (G j₀).z y' ∧ MovesLocalPointTo T (W j) (φ j) y.1 y'.1 := by
    obtain ⟨y', f4, f5, f6⟩ := en p Y T v D x ζ (O j) a1 a2 gd a5 iv hin hζ N _ _ _ _ _ _ _ (nm j) (co j) (co j₀) (im j) y.2.1
    have f7 := f6 _ (l j) (l j₀) (fun d => and_congr (u2 j d) (oc j d)) (u4 j) (cl j) o.1
    obtain ⟨d, f8⟩ := ((C j₀).1 y' f4).1
    replace f8 := pa f8 (hin d⁻¹)
    rw [comp_action_comp_action, mul_inv_cancel, comp_action_one] at f8
    exact ⟨⟨y', f8⟩, ⟨f7, h5 _ f8 f7⟩, f5⟩
  choose y y1 y2 using fun i => this _ _ (z3 (f i).2 (β (f i).2 (n (f i).1)) (κ (f i).2 (f i).1))
  refine ⟨fun i => (f i).2, cl j₀, fun _ => W j₀, fun _ => s j₀, fun i => (y i).1, fun i => ⟨⟨sB _, (y1 i).1⟩, fun k => ⟨tr0 _ _ _ (y1 i) (y1 k), fun ne => ?_⟩⟩⟩
  obtain ⟨σ, μ, b1, ν, b2, b3, b4, E, eG, e, b5⟩ := dp _ _ _ _ (f.injective.ne ne)
  obtain ⟨q, q0, c, c1, c2, c3⟩ := t1_all (D := fun i => G (f i).2) (fun _ => le₀ _) (pow_ne_zero A pp.ne_zero) (fun _ d => h3 _ d) (fun i => z3 (f i).2 (β (f i).2 (n (f i).1)) (κ (f i).2 (f i).1)) ne b1 b2 b3 b4
  refine ⟨_, ⟨_, (zg j₀ (σ ^ q)).1.1, rfl⟩, fun u => ⟨𝒸 (f u).2 (c u), (u2 _ _).2 (c1 u).1, (oc _ _).2 (c u).2.2⟩, fun u => conj_mem_inertia_moves_point (co _) (nm _) (im _) (zg j₀ _) (ie j₀ _) (kd _ _).1 (y2 u) (c1 u).2, E, eG, e, fun o => b5 (mul_left_cancel₀ (Nat.cast_ne_zero.2 q0) ?_)⟩
  have x1 := egD.map_pow_eq_mul_of_additive_on (E := fun d : J => E (𝒸 (f i).2 d.1)) (ad _ E e) b1 q
  have x2 := egD.map_pow_eq_mul_of_additive_on (E := fun d : J => E (𝒸 (f k).2 d.1)) (ad _ E e) b2 q
  rw [← c2] at x1
  rw [← c3] at x2
  exact x1.symm.trans (o.trans x2)
end ProPGrothendieck.MotivicMarkedExtensions.T1.L
