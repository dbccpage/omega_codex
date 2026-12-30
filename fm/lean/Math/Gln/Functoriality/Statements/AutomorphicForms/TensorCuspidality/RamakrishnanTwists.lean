import Gln.Functoriality.Statements.Statements.Cuspidality.FamilyStatements
import Gln.Functoriality.Statements.AutomorphicForms.TensorCuspidality.GL2Products
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.RamakrishnanTwistCriterion
variable {R : Type} [CommRing R] {B : Based R}

theorem ip_add_left₂ (x y z : R) : B.ip (x + y) z = B.ip x z + B.ip y z := by simp
theorem ip_add_right₂ (x y z : R) : B.ip x (y + z) = B.ip x y + B.ip x z := by simp

theorem inner_basis_self (x : R) (hx : x ∈ B.C) : B.ip x x = 1 := by
  rw [B.orth x hx x hx, if_pos rfl]

theorem exists_char_mul_of_ip_mul_pos (L : B.Lem) {π p ω χ : R} (hπ : π ∈ B.C) (hp : p ∈ B.C) (hω : B.Char ω) (hθ : B.θ π * ω = π)
    (hχ : B.Char χ) (h : 0 < B.ip χ (π * p)) : ∃ c, B.Char c ∧ p = c * π := by
  have hc := L.chr χ hχ
  have hw := L.chr ω hω
  have hm : χ * B.θ p ∈ B.C := hc.2.2.1 _ (B.dual p hp).1
  have h1 : B.ip π (χ * B.θ p) = B.ip χ (π * p) := by
    rw [L.symm χ, B.adj]
  rw [← h1, B.orth π hπ _ hm] at h
  have e : π = χ * B.θ p := by
    by_contra hne
    rw [if_neg hne] at h
    exact lt_irrefl _ h
  have e2 : B.θ π = B.θ χ * p := by
    conv_lhs => rw [e]
    rw [map_mul, L.θθ]
  have e3 : π = B.θ χ * p * ω := by
    rw [← e2]; exact hθ.symm
  refine ⟨χ * B.θ ω, hc.2.2.2.1 _ hw.2.1, ?_⟩
  have e1 := hc.1
  have e4 := hw.1
  linear_combination (-(χ * B.θ ω)) * e3 - p * ω * B.θ ω * e1 - p * e4

theorem norm_pos (L : B.Lem) {x : R} (hx : x ∈ B.Pos) (h0 : x ≠ 0) : 1 ≤ B.ip x x := by
  obtain ⟨c, hc, h⟩ := L.ex x hx h0
  have hr := (L.occ c hc x hx).1 h
  have h2 : B.ip x x = B.ip c x + B.ip (x - c) x := by
    rw [← ip_add_left₂]; congr 2; ring
  have := L.nonneg _ hr _ hx
  omega

theorem split (L : B.Lem) {Y : R} (hY : Y ∈ B.Pos) (r : B.rk Y = 4) (hn : 2 ≤ B.ip Y Y)
    (hc : ∀ χ, B.Char χ → ¬ 0 < B.ip χ Y) :
    ∃ x ∈ B.C, ∃ y ∈ B.C, B.rk x = 2 ∧ B.rk y = 2 ∧ Y = x + y := by
  have Y0 : Y ≠ 0 := by
    rintro rfl
    simp at r
  obtain ⟨c, hcC, hcY⟩ := L.ex Y hY Y0
  have hd := (L.occ c hcC Y hY).1 hcY
  have hle := L.rkLe c hcC Y hY hcY
  have hpos := (B.dual c hcC).2.2.2
  have hrd : B.rk (Y - c) = 4 - B.rk c := by rw [map_sub, r]
  have n1 : B.rk c ≠ 1 := fun e => hc c ⟨hcC, e⟩ hcY
  have n4 : B.rk c ≠ 4 := by
    intro e
    have e' := hle.2 (by rw [e, r])
    rw [e'] at hn
    rw [inner_basis_self c hcC] at hn
    omega
  have decomp : ∀ z, B.ip z Y = B.ip z c + B.ip z (Y - c) := by
    intro z
    rw [← ip_add_right₂]; congr 1; ring
  have n3 : B.rk c ≠ 3 := by
    intro e
    have h1 : B.rk (Y - c) = 1 := by rw [hrd, e]; norm_num
    have h2 := (L.rk0 _ hd).2.2 h1
    refine hc _ ⟨h2, h1⟩ ?_
    rw [decomp, inner_basis_self _ h2]
    have := L.nonneg _ (L.ofC _ h2) _ (L.ofC _ hcC)
    omega
  have h4 := hle.1
  have r2 : B.rk c = 2 := by
    rw [r] at h4
    omega
  have rd : B.rk (Y - c) = 2 := by rw [hrd, r2]; norm_num
  have d0 : Y - c ≠ 0 := by
    intro e
    rw [e] at rd
    simp at rd
  obtain ⟨e, heC, he⟩ := L.ex _ hd d0
  have hle2 := L.rkLe e heC _ hd he
  have hpe := (B.dual e heC).2.2.2
  have n1' : B.rk e ≠ 1 := by
    intro h
    refine hc e ⟨heC, h⟩ ?_
    rw [decomp]
    have := L.nonneg _ (L.ofC _ heC) _ (L.ofC _ hcC)
    omega
  have r3 : B.rk e = 2 := by
    have := hle2.1
    rw [rd] at this
    omega
  have e' := hle2.2 (by rw [r3, rd])
  exact ⟨c, hcC, e, heC, r2, r3, by rw [← e']; ring⟩

end TransferCuspidality.RamakrishnanTwistCriterion
namespace TransferCuspidality
open TransferCuspidality.RamakrishnanTwistCriterion in
theorem tensorGL2GL2EqualAdjoint_holds : TensorGL2GL2EqualAdjoint := by
  intro R _ B L π hπ p hp A hA ω r1 r2 hω hθ h1 h2 H
  by_cases hocc : ∃ χ, B.Char χ ∧ 0 < B.ip χ (π * p)
  · obtain ⟨χ, hχ, h⟩ := hocc
    exact exists_char_mul_of_ip_mul_pos L hπ hp hω hθ hχ h
  exfalso
  have hocc' : ∀ χ, B.Char χ → ¬ 0 < B.ip χ (π * p) := fun χ a b => hocc ⟨χ, a, b⟩
  have rA : B.rk A = 3 := by
    have := congrArg B.rk h1
    rw [map_mul, map_add, map_one, L.rkθ, r1] at this
    omega
  have A0 : A ≠ 0 := by
    rintro rfl
    simp at rA
  have i1A : B.ip 1 A = 0 := by
    have e : B.ip (1 * π) π = B.ip 1 (π * B.θ π) := B.adj 1 π π
    rw [one_mul, inner_basis_self π hπ, h1, ip_add_right₂, inner_basis_self 1 B.one] at e
    omega
  have hN : B.ip (π * p) (π * p) = 1 + B.ip A A := by
    have e1 : B.ip (π * p) (π * p) = B.ip π ((π * p) * B.θ p) := B.adj π p (π * p)
    have e2 : (π * p) * B.θ p = (1 + A) * π := by
      rw [mul_assoc, h2]; ring
    have e3 : B.ip ((1 + A) * π) π = B.ip (1 + A) (π * B.θ π) := B.adj _ π π
    rw [e1, e2, L.symm, e3, h1, ip_add_left₂, ip_add_right₂, ip_add_right₂, inner_basis_self 1 B.one, i1A, L.symm A 1, i1A]
    ring
  have hAA := norm_pos L hA A0
  have hY : π * p ∈ B.Pos := L.posMul _ (L.ofC _ hπ) _ (L.ofC _ hp)
  obtain ⟨x, hx, y, hy, rx, ry, e⟩ := split L hY (by rw [map_mul, r1, r2]; norm_num) (by omega) hocc'
  obtain ⟨δ, δ', ψ, hδ, hδ', hψ, t1, t2, t3⟩ := H x hx y hy rx ry e
  have cψ := L.chr ψ hψ
  have cδ := L.chr δ hδ
  have hη : B.Char (B.θ ψ * δ) := (L.chr _ cψ.2.1).2.2.2.1 _ hδ
  have tw1 : B.ip δ (ψ * (A + A)) = B.ip (B.θ ψ * δ) A + B.ip (B.θ ψ * δ) A := by
    have e1 : δ = ψ * (B.θ ψ * δ) := by linear_combination (-δ) * cψ.1
    conv_lhs => rw [e1]
    rw [cψ.2.2.2.2.2, ip_add_right₂]
  have le1 : B.ip (B.θ ψ * δ) A ≤ 1 := by
    have e1 : B.ip ((B.θ ψ * δ) * π) π = B.ip (B.θ ψ * δ) (π * B.θ π) := B.adj _ π π
    rw [h1, ip_add_right₂] at e1
    have c1 : (B.θ ψ * δ) * π ∈ B.C := (L.chr _ hη).2.2.1 _ hπ
    have c2 := L.nonneg _ (L.ofC _ hη.1) _ (L.ofC _ B.one)
    have c3 : B.ip ((B.θ ψ * δ) * π) π ≤ 1 := by
      rw [B.orth _ c1 _ hπ]
      split_ifs <;> norm_num
    omega
  have pxy : x * y ∈ B.Pos := L.posMul _ (L.ofC _ hx) _ (L.ofC _ hy)
  have lhs : B.ip δ (δ + (δ' + x * y)) = 1 + B.ip δ δ' + B.ip δ (x * y) := by
    rw [ip_add_right₂, ip_add_right₂, inner_basis_self δ hδ.1]; ring
  have n1 := L.nonneg _ (L.ofC _ hδ.1) _ (L.ofC _ hδ'.1)
  have n2 := L.nonneg _ (L.ofC _ hδ.1) _ pxy
  by_cases hxy : x = y
  · subst hxy
    have dd : δ = δ' := t2 rfl
    subst dd
    have o1 : 0 < B.ip 1 (x * B.θ x) := by
      have e1 : B.ip (1 * x) x = B.ip 1 (x * B.θ x) := B.adj 1 x x
      rw [← e1, one_mul, inner_basis_self x hx]
      norm_num
    have pxx : x * B.θ x ∈ B.Pos := L.posMul _ (L.ofC _ hx) _ (L.posθ _ (L.ofC _ hx))
    have pA' := (L.occ 1 B.one _ pxx).1 o1
    have e1 : x * x = δ + δ * (x * B.θ x - 1) := by
      linear_combination (-x) * t1
    have n3 := L.nonneg _ (L.ofC _ hδ.1) _ (L.posMul _ (L.ofC _ hδ.1) _ pA')
    have e2 : B.ip δ (x * x) = 1 + B.ip δ (δ * (x * B.θ x - 1)) := by
      rw [e1, ip_add_right₂, inner_basis_self δ hδ.1]
    rw [t3, lhs, inner_basis_self δ hδ.1, e2] at tw1
    omega
  · have n2' : B.ip (π * p) (π * p) = 2 := by
      rw [e, ip_add_left₂, ip_add_right₂, ip_add_right₂, inner_basis_self x hx, inner_basis_self y hy, B.orth x hx y hy, B.orth y hy x hx, if_neg hxy,
        if_neg (Ne.symm hxy)]
      norm_num
    have hA1 : B.ip A A = 1 := by omega
    have hAC : A ∈ B.C := (L.norm1 A hA).2 hA1
    have z : B.ip (B.θ ψ * δ) A = 0 := by
      rw [B.orth _ hη.1 _ hAC, if_neg]
      intro h
      have := hη.2
      rw [h, rA] at this
      omega
    rw [t3, lhs, z] at tw1
    omega
end TransferCuspidality
namespace TransferCuspidality.RamakrishnanTwistCriterion
open TransferCuspidality.LowRankTensorCuspidality
variable {F : Type} [Field F] [NumberField F] {R : Type} [CommRing R] {M : Model F R}

theorem ad_tw {c : Pl F → ℂ} {a : Fam F} (h : ∀ᶠ v in cofinite, c v ≠ 0) : Iso (ad (tw c a)) (ad a) := by
  filter_upwards [h] with v hv
  have e : hom (tw c a) (tw c a) v = hom a a v := by
    simp only [hom, tw, pairs, Multiset.bind_map, Multiset.map_map]
    refine congrArg _ (funext fun x => ?_)
    refine Multiset.map_congr rfl fun y _ => ?_
    simp only [Function.comp, mul_div_mul_left _ _ hv]
  simp only [ad]
  rw [e]

theorem sing_prod {a b : Fam F} (e : Iso a b) : Iso (sing fun v => (a v).prod) (sing fun v => (b v).prod) := by
  filter_upwards [e] with v h
  simp only [sing, h]

theorem fwd (E : Env M) (H : TensorGL2GL2EqualAdjoint) {a a' : Fam F} (ca : IsCuspidalFamily a) (ca' : IsCuspidalFamily a') (ra : Rank a 2) (ra' : Rank a' 2)
    (e : Iso (ad a) (ad a')) : ∃ c, IsUnitaryHeckeCharacter₂ c ∧ Iso a' (tw c a) := by
  obtain ⟨α, β, -, hχ, ta, -, -, hC, hr, tA, hA, pA, -, hT⟩ := base E ca ra
  obtain ⟨α', β', -, -, ta', -, -, hC', hr', tA', hA', -, -, -⟩ := base E ca' ra'
  have hg : M.g (ad a') = M.g (ad a) := ((M.inj _ _ tA tA').2 e).symm
  rw [hg] at hA'
  have tt := tAut_ten_of_tAut E ta ta'
  have key := H R M.B E.L (M.g a) hC (M.g a') hC' _ pA _ hr hr' (char_g E hχ) hT.2.2.2.2.1 hA hA' ?_
  · exact (twist_iff E ta' ta).1 key
  · intro x hx y hy rx ry e0
    obtain ⟨x0, cx, tx, rx0, rfl⟩ := of_basis E hx (n := 2) (by simpa using rx)
    obtain ⟨y0, cy, ty, ry0, rfl⟩ := of_basis E hy (n := 2) (by simpa using ry)
    have i0 : Iso (tensorSatake a a') (x0 + y0) := (M.inj _ _ tt (taut_add E tx ty)).1 (by
      rw [M.mul a a' ta ta', M.add x0 y0 tx ty, e0])
    have i1 := split2 E ca ca' ra ra' rx0 ry0 i0
    have cψ : IsUnitaryHeckeCharacter₂ ((fun v => (a v).prod) * fun v => (a' v).prod) :=
      ((E.K.dec F).chr _ (chr_prod E ca)).2.2.1 _ (chr_prod E ca')
    have cx' := chr_prod E cx
    have cy' := chr_prod E cy
    have tr : IsTemperedAutomorphic (sing (fun v => (y0 v).prod) + tensorSatake x0 y0) := taut_add E (taut_sing E cy') (tAut_ten_of_tAut E tx ty)
    have tl : IsTemperedAutomorphic (ad a + ad a') := taut_add E tA tA'
    refine ⟨_, _, _, char_g E cx', char_g E cy', char_g E cψ, ?_, ?_, ?_⟩
    · obtain ⟨α1, β1, e1, h1, -, -, -, -, -, -, -, -, -, hT1⟩ := base E cx rx0
      have e2 : Iso (sing fun v => (x0 v).prod) (sing (α1 * β1)) := by
        filter_upwards [e1] with v h
        simp [sing, h, two]
      rw [(M.inj _ _ (taut_sing E cx') (taut_sing E h1)).2 e2]
      exact hT1.2.2.2.2.1
    · intro h
      exact (M.inj _ _ (taut_sing E cx') (taut_sing E cy')).2 (sing_prod ((M.inj _ _ tx ty).1 h))
    · have := (M.inj _ _ (taut_tw E cψ tl) (taut_add E (taut_sing E cx') tr)).2 i1
      rw [g_tw E cψ tl, M.add _ _ tA tA', M.add _ _ (taut_sing E cx') tr, M.add _ _ (taut_sing E cy') (tAut_ten_of_tAut E tx ty),
        M.mul _ _ tx ty, hg] at this
      exact this

end TransferCuspidality.RamakrishnanTwistCriterion
namespace TransferCuspidality
open TransferCuspidality.RamakrishnanTwistCriterion TransferCuspidality.LowRankTensorCuspidality in
theorem adTwist : CuspidalityInputs → AdmissibleTransfers → MOD → BasedRingDictionaryHolds → BasedRingBasicLemmas → TensorGL2GL2EqualAdjoint → AdTwist := by
  intro K T Mo Di K0 H F _ _ hF f f' a a' pf pf' n2 n2'
  obtain ⟨R, _, ⟨M⟩⟩ := Mo F (T.1 F hF)
  have E : Env M := ⟨K, T.1 F hF, Di F (T.1 F hF) R M, K0 R M.B⟩
  have ra : Rank a 2 := n2 ▸ (K.dec F).rankP f a pf
  have ra' : Rank a' 2 := n2' ▸ (K.dec F).rankP f' a' pf'
  refine ⟨fwd E H ⟨f, pf⟩ ⟨f', pf'⟩ ra ra', ?_⟩
  rintro ⟨c, hc, e⟩
  have nz : ∀ᶠ v in cofinite, c v ≠ 0 :=
    ((K.ops F).2.2 _ hc).2.2.2.mono fun v h hv => h.1 (by simp [hv])
  exact (K.l0 F).symm _ _ ((K.l0 F).trans _ _ _ ((K.l0 F).adI _ _ e) (ad_tw nz))
end TransferCuspidality
end
