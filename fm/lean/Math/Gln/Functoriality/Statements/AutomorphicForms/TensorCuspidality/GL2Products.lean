import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.LowRankTensorCuspidality
variable {F : Type} [Field F] [NumberField F] {R : Type} [CommRing R]

structure Env (M : Model F R) : Prop where
  K : CuspidalityInputs
  T : TransfersOverField F
  D : BasedRingDictionary M
  L : M.B.Lem

variable {M : Model F R}

theorem taut_cusp (E : Env M) {a : Fam F} (h : IsCuspidalFamily a) {n : ℕ} (hr : Rank a n) (hn : n ≤ 6) : IsTemperedAutomorphic a :=
  ⟨(E.K.dec F).ofCusp a h, (E.K.tena F E.T).2.2.2.2.1 a n h hr hn⟩

theorem tAut_ten_of_tAut (E : Env M) {a b : Fam F} (h : IsTemperedAutomorphic a) (h' : IsTemperedAutomorphic b) : IsTemperedAutomorphic (tensorSatake a b) :=
  ((E.K.tena F E.T).2.1 a b h h').1

theorem taut_hom (E : Env M) {a b : Fam F} (h : IsTemperedAutomorphic a) (h' : IsTemperedAutomorphic b) : IsTemperedAutomorphic (hom a b) :=
  ((E.K.tena F E.T).2.1 a b h h').2

theorem taut_add (E : Env M) {a b : Fam F} (h : IsTemperedAutomorphic a) (h' : IsTemperedAutomorphic b) : IsTemperedAutomorphic (a + b) :=
  ⟨(E.K.dec F).add a b h.1 h'.1, ((E.K.l0 F).tempered_add_iff a b).2 ⟨h.2, h'.2⟩⟩

theorem taut_sing (E : Env M) {c : Pl F → ℂ} (h : IsUnitaryHeckeCharacter₂ c) : IsTemperedAutomorphic (sing c) := ((E.D.chrT c h).1)

theorem taut_tw (E : Env M) {c : Pl F → ℂ} (h : IsUnitaryHeckeCharacter₂ c) {a : Fam F} (ha : IsTemperedAutomorphic a) : IsTemperedAutomorphic (tw c a) :=
  ((E.D.chrT c h).2 a ha).1

theorem g_tw (E : Env M) {c : Pl F → ℂ} (h : IsUnitaryHeckeCharacter₂ c) {a : Fam F} (ha : IsTemperedAutomorphic a) :
    M.g (tw c a) = M.g (sing c) * M.g a := ((E.D.chrT c h).2 a ha).2

theorem char_g (E : Env M) {c : Pl F → ℂ} (h : IsUnitaryHeckeCharacter₂ c) : M.B.Char (M.g (sing c)) :=
  (E.D.chr _).2 ⟨c, h, rfl⟩

theorem chr_prod (E : Env M) {b : Fam F} (h : IsCuspidalFamily b) : IsUnitaryHeckeCharacter₂ (fun v => (b v).prod) :=
  ((E.K.ops F).2.2 b h).2.1

theorem twist_iff (E : Env M) {a b : Fam F} (ha : IsTemperedAutomorphic a) (hb : IsTemperedAutomorphic b) :
    (∃ c, M.B.Char c ∧ M.g a = c * M.g b) ↔ ∃ c, IsUnitaryHeckeCharacter₂ c ∧ Iso a (tw c b) := by
  constructor
  · rintro ⟨c, hc, e⟩
    obtain ⟨c0, h0, rfl⟩ := (E.D.chr c).1 hc
    exact ⟨c0, h0, (M.inj _ _ ha (taut_tw E h0 hb)).1 (by rw [g_tw E h0 hb, e])⟩
  · rintro ⟨c, hc, e⟩
    exact ⟨_, char_g E hc, by rw [← g_tw E hc hb]; exact (M.inj _ _ ha (taut_tw E hc hb)).2 e⟩

theorem of_basis (E : Env M) {x : R} (hx : x ∈ M.B.C) {n : ℕ} (hr : M.B.rk x = n) :
    ∃ b, IsCuspidalFamily b ∧ IsTemperedAutomorphic b ∧ Rank b n ∧ M.g b = x := by
  obtain ⟨b, cb, tb, rfl⟩ := (M.memC x).1 hx
  have t : IsTemperedAutomorphic b := ⟨(E.K.dec F).ofCusp b cb, tb⟩
  exact ⟨b, cb, t, (E.D.rank b n t).1 hr, rfl⟩

theorem split2 (E : Env M) {a a' x y : Fam F} (ca : IsCuspidalFamily a) (ca' : IsCuspidalFamily a') (ra : Rank a 2) (ra' : Rank a' 2)
    (rx : Rank x 2) (ry : Rank y 2) (e : Iso (tensorSatake a a') (x + y)) :
    Iso (tw ((fun v => (a v).prod) * fun v => (a' v).prod) (ad a + ad a'))
      (sing (fun v => (x v).prod) + (sing (fun v => (y v).prod) + tensorSatake x y)) := by
  filter_upwards [ra, ra', rx, ry, e, ((E.K.ops F).2.2 a ca).2.2.2, ((E.K.ops F).2.2 a' ca').2.2.2]
    with v h1 h2 h3 h4 h5 h6 h7
  exact E.K.l4.1 (a v) (a' v) (x v) (y v) h1 h2 h3 h4 h6.1 h7.1 h5

theorem split3 (E : Env M) {α β : Pl F → ℂ} {a' x y : Fam F} (h0 : ∀ᶠ v in cofinite, 0 ∉ two α β v) (ca' : IsCuspidalFamily a')
    (ra' : Rank a' 3) (rx : Rank x 3) (ry : Rank y 3) (e : Iso (tensorSatake (two α β) a') (x + y)) :
    Iso (tw (fun v => (a' v).prod) (sym α β 3) + tw ((α * β) * fun v => (a' v).prod) (tensorSatake (two α β) (ad a')))
      (sing (fun v => (x v).prod) + sing (fun v => (y v).prod) +
        (tw (fun v => (x v).prod) (hom y x) + tw (fun v => (y v).prod) (hom x y))) := by
  filter_upwards [ra', rx, ry, e, h0, ((E.K.ops F).2.2 a' ca').2.2.2] with v h1 h2 h3 h4 h5 h6
  have hα : α v ≠ 0 := fun h => h5 (by simp [two, h])
  have hβ : β v ≠ 0 := fun h => h5 (by simp [two, h])
  exact E.K.l4.2 (α v) (β v) (a' v) (x v) (y v) h1 h2 h3 hα hβ h6.1 h4

theorem base (E : Env M) {a : Fam F} (ca : IsCuspidalFamily a) (ra : Rank a 2) : ∃ α β : Pl F → ℂ, Iso a (two α β) ∧ IsUnitaryHeckeCharacter₂ (α * β) ∧
    IsTemperedAutomorphic a ∧ IsTemperedAutomorphic (two α β) ∧ M.g (two α β) = M.g a ∧ M.g a ∈ M.B.C ∧ M.B.rk (M.g a) = 2 ∧ IsTemperedAutomorphic (ad a) ∧
    M.g a * M.B.θ (M.g a) = 1 + M.g (ad a) ∧ M.g (ad a) ∈ M.B.Pos ∧ (∀ᶠ v in cofinite, 0 ∉ two α β v) ∧
    M.B.Tow (M.g a) (M.g (sing (α * β))) fun k => M.g (sym α β k) := by
  obtain ⟨α, β, e⟩ := (E.K.l3 F).two a ra
  have ta : IsTemperedAutomorphic a := taut_cusp E ca ra (by norm_num)
  have c2 : IsCuspidalFamily (two α β) := (E.K.dec F).isoC _ _ e ca
  obtain ⟨h1, h2, h3⟩ := E.D.tow α β c2
  have hg : M.g (two α β) = M.g a := ((M.inj _ _ ta h2).2 e).symm
  rw [hg] at h3
  obtain ⟨h4, h5⟩ := E.D.adj a ca ta.2
  refine ⟨α, β, e, h1, ta, h2, hg, (E.D.cusp a ta).2 ca, ?_, h4, h5, E.D.pos _ h4, ?_, h3⟩
  · simpa using M.rk a 2 ta ra
  · exact ((E.K.ops F).2.2 _ c2).2.2.2.mono fun v h => h.1

theorem case2 (E : Env M) (H : TensorGL2GL2Criterion) {a a' : Fam F} (ca : IsCuspidalFamily a) (ca' : IsCuspidalFamily a') (ra : Rank a 2) (ra' : Rank a' 2)
    (hs : ¬ SelfTw a) : (IsCuspidalFamily (tensorSatake a a') ↔ ¬ ∃ c, IsUnitaryHeckeCharacter₂ c ∧ Iso a' (tw c a)) ∧
      (Iso (ad a) (ad a') ↔ ∃ c, IsUnitaryHeckeCharacter₂ c ∧ Iso a' (tw c a)) := by
  obtain ⟨α, β, -, hχ, ta, -, -, hC, hr, tA, hA, pA, -, hT⟩ := base E ca ra
  obtain ⟨α', β', -, -, ta', -, -, hC', hr', tA', hA', pA', -, -⟩ := base E ca' ra'
  have tt := tAut_ten_of_tAut E ta ta'
  have hst : ¬ M.B.Stw (M.g a) := fun h => hs ((E.D.stw a ta).1 h)
  have key := H R M.B E.L (M.g a) hC (M.g a') hC' _ pA _ pA' (M.g (sing (α * β))) hr hr' (char_g E hχ) hT.2.2.2.2.1 hA hA' hst ?_
  · obtain ⟨k1, k2⟩ := key
    rw [← M.mul a a' ta ta', E.D.cusp _ tt, twist_iff E ta' ta] at k1
    rw [M.inj _ _ tA tA', twist_iff E ta' ta] at k2
    exact ⟨k1, k2⟩
  · intro x hx y hy rx ry e
    obtain ⟨x0, cx, tx, rx0, rfl⟩ := of_basis E hx (n := 2) (by simpa using rx)
    obtain ⟨y0, cy, ty, ry0, rfl⟩ := of_basis E hy (n := 2) (by simpa using ry)
    have i0 : Iso (tensorSatake a a') (x0 + y0) := (M.inj _ _ tt (taut_add E tx ty)).1 (by
      rw [M.mul a a' ta ta', M.add x0 y0 tx ty, e])
    have i1 := split2 E ca ca' ra ra' rx0 ry0 i0
    have cψ : IsUnitaryHeckeCharacter₂ ((fun v => (a v).prod) * fun v => (a' v).prod) :=
      ((E.K.dec F).chr _ (chr_prod E ca)).2.2.1 _ (chr_prod E ca')
    have cx' := chr_prod E cx
    have cy' := chr_prod E cy
    have tr : IsTemperedAutomorphic (sing (fun v => (y0 v).prod) + tensorSatake x0 y0) := taut_add E (taut_sing E cy') (tAut_ten_of_tAut E tx ty)
    have tl : IsTemperedAutomorphic (ad a + ad a') := taut_add E tA tA'
    refine ⟨_, _, _, E.D.pos _ tr, char_g E cx', char_g E cψ, ?_⟩
    have := (M.inj _ _ (taut_tw E cψ tl) (taut_add E (taut_sing E cx') tr)).2 i1
    rw [g_tw E cψ tl, M.add _ _ tA tA', M.add _ _ (taut_sing E cx') tr] at this
    exact this

theorem case3 (E : Env M) (H : TensorGL2GL3Criterion) {a a' : Fam F} (ca : IsCuspidalFamily a) (ca' : IsCuspidalFamily a') (ra : Rank a 2) (ra' : Rank a' 3)
    (hs : ¬ SelfTw a) : IsCuspidalFamily (tensorSatake a a') ↔ ¬ ∃ c, IsUnitaryHeckeCharacter₂ c ∧ Iso a' (tw c (ad a)) := by
  obtain ⟨α, β, ea, hχ, ta, t2, hg, hC, hr, tA, hA, pA, h0, hT⟩ := base E ca ra
  have ta' : IsTemperedAutomorphic a' := taut_cusp E ca' ra' (by norm_num)
  have hC' := (E.D.cusp a' ta').2 ca'
  have hr' : M.B.rk (M.g a') = 3 := by simpa using M.rk a' 3 ta' ra'
  obtain ⟨tA', hA'⟩ := E.D.adj a' ca' ta'.2
  have tt := tAut_ten_of_tAut E ta ta'
  have hst : ¬ M.B.Stw (M.g a) := fun h => hs ((E.D.stw a ta).1 h)
  obtain ⟨hπ, hω, -, -, hθ, hS0, hS1, hS, hP⟩ := hT
  have hAlg : M.g (sing (α * β)) * (M.g a * M.g (ad a)) = M.g (sym α β 3) + M.g (sing (α * β)) * M.g a := by
    have s0 : M.g (sym α β 0) = 1 := hS0
    have s1 : M.g (sym α β 1) = M.g a := hS1
    have h2 : M.g a * M.g (sym α β 1) = M.g (sym α β 2) + M.g (sing (α * β)) * M.g (sym α β 0) := hS 0
    have h3 : M.g a * M.g (sym α β 2) = M.g (sym α β 3) + M.g (sing (α * β)) * M.g (sym α β 1) := hS 1
    rw [s0, s1] at h2
    rw [s1] at h3
    linear_combination (-(M.g (sing (α * β)) * M.g a)) * hA + (M.g a * M.g a) * hθ + M.g a * h2 + h3
  have key := H R M.B E.L (M.g a) hC (M.g a') hC' _ pA _ (E.D.pos _ tA') _ (hP 3) (M.g (sing (α * β))) hr hr'
    (char_g E hχ) hθ hA hA' hAlg hst ?_
  · rw [← M.mul a a' ta ta', E.D.cusp _ tt, twist_iff E ta' tA] at key
    exact key
  · intro x hx y hy rx ry e
    obtain ⟨x0, cx, tx, rx0, rfl⟩ := of_basis E hx (n := 3) (by simpa using rx)
    obtain ⟨y0, cy, ty, ry0, rfl⟩ := of_basis E hy (n := 3) (by simpa using ry)
    have i0 : Iso (tensorSatake (two α β) a') (x0 + y0) := (M.inj _ _ (tAut_ten_of_tAut E t2 ta') (taut_add E tx ty)).1 (by
      rw [M.mul _ _ t2 ta', M.add x0 y0 tx ty, hg, e])
    have i1 := split3 E h0 ca' ra' rx0 ry0 i0
    have cδ := chr_prod E ca'
    have cx' := chr_prod E cx
    have cy' := chr_prod E cy
    have cωδ : IsUnitaryHeckeCharacter₂ ((α * β) * fun v => (a' v).prod) := ((E.K.dec F).chr _ hχ).2.2.1 _ cδ
    have t3 : IsTemperedAutomorphic (sym α β 3) := (E.K.tena F E.T).2.2.2.2.2 α β 3 ((E.K.dec F).isoC _ _ ea ca)
    have t4 : IsTemperedAutomorphic (tensorSatake (two α β) (ad a')) := tAut_ten_of_tAut E t2 tA'
    have tr : IsTemperedAutomorphic (tw (fun v => (x0 v).prod) (hom y0 x0) + tw (fun v => (y0 v).prod) (hom x0 y0)) :=
      taut_add E (taut_tw E cx' (taut_hom E ty tx)) (taut_tw E cy' (taut_hom E tx ty))
    have tc : IsTemperedAutomorphic (sing (fun v => (x0 v).prod) + sing (fun v => (y0 v).prod)) :=
      taut_add E (taut_sing E cx') (taut_sing E cy')
    refine ⟨_, _, M.g (sing fun v => (a' v).prod), _, E.D.pos _ tr, char_g E cx', char_g E cy', char_g E cδ, ?_⟩
    have := (M.inj _ _ (taut_add E (taut_tw E cδ t3) (taut_tw E cωδ t4)) (taut_add E tc tr)).2 i1
    rw [M.add _ _ (taut_tw E cδ t3) (taut_tw E cωδ t4), g_tw E cδ t3, g_tw E cωδ t4, M.mul _ _ t2 tA', hg,
      E.D.chrM _ _ hχ cδ, M.add _ _ tc tr, M.add _ _ (taut_sing E cx') (taut_sing E cy')] at this
    rw [show M.g (sing fun v => (a' v).prod) * M.g (sym α β 3) +
      M.g (sing (α * β)) * M.g (sing fun v => (a' v).prod) * (M.g a * M.g (ad a')) = _ from this]

end TransferCuspidality.LowRankTensorCuspidality
namespace TransferCuspidality
open TransferCuspidality.LowRankTensorCuspidality in
theorem rankTwoTensorCuspCriterion_of_basedRing : CuspidalityInputs → AdmissibleTransfers → MOD → BasedRingDictionaryHolds → BasedRingBasicLemmas → TensorGL2GL2Criterion → TensorGL2GL3Criterion → RamakrishnanWangTensorCuspCriterion := by
  intro K T Mo Di K0 H2 H3 F _ _ hF f f' a a' pf pf' n2 hs
  obtain ⟨R, _, ⟨M⟩⟩ := Mo F (T.1 F hF)
  have E : Env M := ⟨K, T.1 F hF, Di F (T.1 F hF) R M, K0 R M.B⟩
  have ra : Rank a 2 := n2 ▸ (K.dec F).rankP f a pf
  refine ⟨fun n' => ?_, fun n' => ?_⟩
  · exact case2 E H2 ⟨f, pf⟩ ⟨f', pf'⟩ ra (n' ▸ (K.dec F).rankP f' a' pf') hs
  · exact case3 E H3 ⟨f, pf⟩ ⟨f', pf'⟩ ra (n' ▸ (K.dec F).rankP f' a' pf') hs
end TransferCuspidality
end
