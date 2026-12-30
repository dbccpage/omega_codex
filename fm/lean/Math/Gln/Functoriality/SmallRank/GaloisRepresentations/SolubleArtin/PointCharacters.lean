import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.MonomialObjects
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers

theorem eig : Eig := by
  refine ⟨CocycleEigenvalues.multiset_eq, ?_⟩
  intro Γ _ X _ _ c g
  refine ⟨CocycleEigenvalues.ev_clause c g, CocycleEigenvalues.cyc_clause c g, fun h => CocycleEigenvalues.cocycleChar_conj c g h, ?_, CocycleEigenvalues.cocycleChar_inv c g, ?_, ?_⟩
  · exact CocycleEigenvalues.cocycle_character_eq_finsum_orbits c g
  · intro X' _ _ c'
    exact ⟨CocycleEigenvalues.cocycleChar_prod c c' g, fun x x' hT hT' hs ha => CocycleEigenvalues.cocycle_character_eq_of_agree_on_stabilizer c c' g x x' hT hT' hs ha⟩
  · intro x ψ hT
    exact CocycleEigenvalues.exists_cocycle_extending_stabilizer_character x ψ hT

end SolubleTowers
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.DescentFrobeniusTraces
variable {Γ : Type} [Group Γ] {X : Type} [MulAction Γ X]

theorem cocycle_character_mul_left_of_kill (e : Coc Γ X) {N : Subgroup Γ} (h : e.Kill N) {n : Γ} (hn : n ∈ N) (g : Γ) : e.ch (n * g) = e.ch g := by
  unfold Coc.ch
  refine finsum_congr fun x => ?_
  have a := h n hn (g • x)
  have e1 : (n * g) • x = g • x := by rw [mul_smul]; exact a.1
  rw [e1, e.cocycle_mul₂, a.2, one_mul]

theorem cocycle_character_eq_at_one_of_mem (e : Coc Γ X) {N : Subgroup Γ} (h : e.Kill N) {n : Γ} (hn : n ∈ N) : e.ch n = e.ch 1 := by
  simpa using cocycle_character_mul_left_of_kill e h hn 1

theorem ev_pow {t : Multiset ℂ} {θ : Γ → ℂ} {g : Γ} (h : IsEigenvalueMultiset t θ g) (p : ℕ) : IsEigenvalueMultiset (t.map (· ^ p)) θ (g ^ p) := fun j => by
  rw [Multiset.map_map, ← pow_mul, ← h (p * j)]
  exact congrArg _ (Multiset.map_congr rfl fun a _ => by simp [pow_mul])

theorem no_fix {η : Γ →* ℂˣ} {p : ℕ} (hp : p.Prime) (hη : ∀ g, η g ^ p = 1) (ht : Trs X (⊤ : Subgroup Γ)) (hn : ¬ Trs X η.ker)
    {g : Γ} (hg : η g ≠ 1) (x : X) : g • x ≠ x := by
  intro fx
  have := Fact.mk hp
  have hgp : IsPrimitiveRoot (η g : ℂ) p := by
    have h1 : IsPrimitiveRoot (η g) p := by
      have := IsPrimitiveRoot.orderOf (η g)
      rwa [orderOf_eq_prime (hη g) hg] at this
    exact h1.map_of_injective (f := Units.coeHom ℂ) Units.val_injective
  have st : g ∈ MulAction.stabilizer Γ x := fx
  have all : ∀ y : X, ∃ h : Γ, h ∈ η.ker ∧ h • x = y := by
    intro y
    obtain ⟨γ, -, rfl⟩ := ht.2 x y
    have e0 : ((η γ : ℂ)) ^ p = 1 := by rw [← Units.val_pow_eq_pow_val, hη γ, Units.val_one]
    obtain ⟨m, -, hm⟩ := hgp.eq_pow_of_pow_eq_one e0
    have fm : (g ^ m)⁻¹ ∈ MulAction.stabilizer Γ x := inv_mem (pow_mem st m)
    refine ⟨γ * (g ^ m)⁻¹, ?_, by rw [mul_smul]; exact congrArg _ fm⟩
    have e1 : η γ = η g ^ m := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hm.symm)
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, e1, mul_inv_cancel]
  exact hn ⟨ht.1, fun a b => by
    obtain ⟨h₁, k₁, r₁⟩ := all a
    obtain ⟨h₂, k₂, r₂⟩ := all b
    exact ⟨h₂ * h₁⁻¹, mul_mem k₂ (inv_mem k₁), by rw [mul_smul, ← r₁, inv_smul_smul, r₂]⟩⟩

theorem cocycle_character_eq_zero_of_no_fixed (e : Coc Γ X) {g : Γ} (h : ∀ x : X, g • x ≠ x) : e.ch g = 0 := by
  unfold Coc.ch
  simp [h]

theorem ex_stab {η : Γ →* ℂˣ} (hk : Trs X η.ker) {g : Γ} (hg : η g ≠ 1) : ∃ (h : Γ) (x : X), η h ≠ 1 ∧ h • x = x := by
  obtain ⟨x⟩ := hk.1
  obtain ⟨k, hk', e⟩ := hk.2 x (g • x)
  refine ⟨k⁻¹ * g, x, ?_, by rw [mul_smul, ← e, inv_smul_smul]⟩
  rw [map_mul, map_inv, MonoidHom.mem_ker.1 hk', inv_one, one_mul]
  exact hg

def pc (e : Coc Γ X) (A : Subgroup Γ) (hA : Fix X A) (x : X) : A →* ℂ :=
  (Units.coeHom ℂ).comp (MonoidHom.mk' (fun a : A => e.1 a x) fun a b => by
    show e.1 ((a : Γ) * b) x = _
    rw [e.cocycle_mul₂, hA _ b.2 x])

theorem ex_nz [Finite X] (e : Coc Γ X) {A : Subgroup Γ} (hA : Fix X A) (hR : e.Reg A) {h : Γ} {x₀ : X} (f : h • x₀ = x₀) :
    ∃ a ∈ A, e.ch (h * a) ≠ 0 := by
  by_contra H
  push Not at H
  have := Fintype.ofFinite X
  have inj : Function.Injective (pc e A hA) := fun x y E => hR x y fun a ha => by
    have := DFunLike.congr_fun E ⟨a, ha⟩
    exact Units.ext this
  have li := (linearIndependent_monoidHom A ℂ).comp _ inj
  have z := Fintype.linearIndependent_iff.1 li (fun x => if h • x = x then (e.1 h x : ℂ) else 0) (by
    funext a
    have := H a a.2
    unfold Coc.ch at this
    rw [finsum_eq_sum_of_fintype] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp, Pi.zero_apply]
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) this
    have e1 : (h * (a : Γ)) • x = h • x := by rw [mul_smul, hA _ a.2 x]
    rw [e1]
    split_ifs
    · rw [e.cocycle_mul₂, hA _ a.2 x]; simp [pc]
    · simp) x₀
  simp only [f, if_true] at z
  exact (e.1 h x₀).ne_zero z

end SolubleTowers.DescentFrobeniusTraces
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.PointCocycles
variable {Γ : Type} [Group Γ] {X : Type} [MulAction Γ X]
theorem cocycle_apply_one₄ (c : Coc Γ X) (x : X) : c.1 1 x = 1 := by
  have h := c.cocycle_mul₂ 1 1 x
  rw [mul_one, one_smul] at h
  exact (mul_eq_left.1 h.symm)
theorem cocycle_smul_eq_conj_of_fixed (c : Coc Γ X) {a h : Γ} {x : X} (hx : (h⁻¹ * a * h) • x = x) :
    c.1 a (h • x) = c.1 (h⁻¹ * a * h) x := by
  have e1 := c.cocycle_mul₂ a h x
  have e2 := c.cocycle_mul₂ h (h⁻¹ * a * h) x
  rw [hx] at e2
  have e3 : h * (h⁻¹ * a * h) = a * h := by group
  rw [e3, e1] at e2
  rw [mul_comm (c.1 h x)] at e2
  exact mul_right_cancel e2
theorem cocycle_exists_stabilizer_hom (c : Coc Γ X) (x : X) : ∃ f : MulAction.stabilizer Γ x →* ℂˣ, ∀ h, f h = c.1 h x :=
  ⟨{ toFun := fun h => c.1 h x, map_one' := cocycle_apply_one₄ c x,
     map_mul' := fun a b => by
      show c.1 (a * b) x = _
      rw [c.cocycle_mul₂, MulAction.mem_stabilizer_iff.1 b.2] }, fun _ => rfl⟩
theorem cocycle_character_eq_one_of_trivial (c : Coc Γ X) {g : Γ} (hg : ∀ x, g • x = x ∧ c.1 g x = 1) : c.ch g = c.ch 1 := by
  refine finsum_congr fun x => ?_
  simp [hg x, cocycle_apply_one₄ c x]
theorem exists_cocycle_pow_character_eq (S : Sys Γ) [Finite X] (E : Eig) (bs : S.Base) (e : Coc Γ X) (ok : S.Ok e) (x₁ : X)
    (μ : MulAction.stabilizer Γ x₁ →* ℂˣ) (hμ : ∀ h, μ h ^ S.p = e.1 h x₁) (N : Subgroup Γ) (hN : N ∈ S.Lv)
    (hk : ∀ n ∈ N, ∃ hn : n ∈ MulAction.stabilizer Γ x₁, μ ⟨n, hn⟩ = 1) :
    ∃ φ : Coc Γ X, S.Adm φ ∧ S.Ok (φ ^ S.p) ∧ (φ ^ S.p).ch = e.ch := by
  obtain ⟨adm, tr, reg⟩ := ok
  have nA : S.A.Normal := (bs.2.2.2.2.2.1 _ bs.2.2.2.2.1).1
  have nN : N.Normal := (bs.2.2.2.2.2.1 _ hN).1
  obtain ⟨φ, h1, h2⟩ := (E.2 Γ X e 1).2.2.2.2.2.2 x₁ μ tr
  have kill := h2 N nN hk
  have val : ∀ h : MulAction.stabilizer Γ x₁, (φ ^ S.p).1 h x₁ = e.1 h x₁ := fun h => by
    rw [Coc.pow_ap, h1, hμ]
  have key : ∀ a ∈ S.A, ∀ x, (φ ^ S.p).1 a x = e.1 a x := fun a ha x => by
    obtain ⟨h, -, rfl⟩ := tr.2 x₁ x
    have m : h⁻¹ * a * h ∈ S.A := by
      have := nA.conj_mem a ha h⁻¹
      simpa using this
    have f := adm.2.1 _ m x₁
    rw [cocycle_smul_eq_conj_of_fixed _ f, cocycle_smul_eq_conj_of_fixed _ f]
    exact val ⟨_, MulAction.mem_stabilizer_iff.2 f⟩
  refine ⟨φ, ⟨adm.1, adm.2.1, N, hN, kill⟩, ⟨⟨adm.1, adm.2.1, N, hN, fun n hn x => ⟨(kill n hn x).1, ?_⟩⟩, tr,
    fun x y h => reg x y fun a ha => by rw [← key a ha x, ← key a ha y]; exact h a ha⟩, ?_⟩
  · rw [Coc.pow_ap, (kill n hn x).2, one_pow]
  · have := adm.1
    funext g
    exact ((E.2 Γ X (φ ^ S.p) g).2.2.2.2.2.1 X e).2 x₁ x₁ tr tr rfl fun h hh => val ⟨h, hh⟩
theorem idx_pow {H H' : Subgroup Γ} (κ : H →* ℂˣ) (hk : ∀ g : H, κ g = 1 ↔ (g : Γ) ∈ H') {p a : ℕ} (pp : p.Prime)
    (hn : ∀ g, κ g ^ (p ^ a) = 1) (hne : ∃ g, κ g ≠ 1) : ∃ b, 0 < b ∧ H'.relIndex H = p ^ b := by
  have e : H'.subgroupOf H = κ.ker := by
    ext g; rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, hk]
  have : NeZero (p ^ a) := ⟨(pow_pos pp.pos a).ne'⟩
  have le : κ.range ≤ rootsOfUnity (p ^ a) ℂ := by
    rintro _ ⟨g, rfl⟩
    exact (mem_rootsOfUnity _ _).2 (hn g)
  have d : Nat.card κ.range ∣ p ^ a := by
    have := Subgroup.card_dvd_of_le le
    rwa [Complex.card_rootsOfUnity] at this
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow pp).1 d
  refine ⟨b, Nat.pos_of_ne_zero fun b0 => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := hne
    rw [b0, pow_zero] at hb
    have : Subsingleton κ.range := (Nat.card_eq_one_iff_unique.1 hb).1
    exact hg (congrArg Subtype.val (Subsingleton.elim (⟨κ g, g, rfl⟩ : κ.range) 1))
  · rw [Subgroup.relIndex, e, Subgroup.index_ker, hb]
end SolubleTowers.PointCocycles
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.MarkedCocycles
open SolubleTowers
variable {Γ : Type} [Group Γ] {X : Type} [MulAction Γ X]

theorem cocycle_conj_of_normal_fix (c : Coc Γ X) {A : Subgroup Γ} (nA : A.Normal) (fx : Fix X A) (a : Γ) {i : Γ} (hi : i ∈ A) (y : X) :
    c.1 (a⁻¹ * i * a) y = c.1 i (a • y) := by
  have m : a⁻¹ * i * a ∈ A := nA.conj_mem' i hi a
  have e1 := c.cocycle_mul₂ a (a⁻¹ * i * a) y
  have e2 := c.cocycle_mul₂ i a y
  rw [fx _ m y] at e1
  have e3 : a * (a⁻¹ * i * a) = i * a := by group
  rw [e3, e2] at e1
  exact mul_right_cancel ((mul_comm _ _).trans e1.symm)

theorem pick (f : X → ℂˣ) {x₀ : X} (hf : ∀ x, x ≠ x₀ → f x = 1) (h1 : f x₀ ≠ 1) (h2 : f x₀ * f x₀ ≠ 1) {u v u' v' : X}
    (hu : u = x₀) (hv : v ≠ x₀) (h : f u * (f v)⁻¹ = f u' * (f v')⁻¹) : u' = x₀ := by
  subst hu
  by_contra hne
  rw [hf v hv, hf u' hne] at h
  simp only [inv_one, mul_one, one_mul] at h
  by_cases hv' : v' = u
  · subst hv'
    exact h2 (mul_eq_one_iff_eq_inv.2 h)
  · rw [hf v' hv'] at h
    exact h1 (by simpa using h)

structure OrderFiveMarking (A N : Subgroup Γ) (χ : Coc Γ X) (i : Γ) (x₀ : X) : Prop where
  nA : A.Normal
  nN : N.Normal
  fx : Fix X A
  tr : Trs X (⊤ : Subgroup Γ)
  hi : i ∈ N ⊓ A
  ho : orderOf (χ.1 i x₀) = 5
  h1 : ∀ x, x ≠ x₀ → χ.1 i x = 1

variable {A N : Subgroup Γ} {χ : Coc Γ X} {i : Γ} {x₀ : X}

theorem OrderFiveMarking.ne1 (m : OrderFiveMarking A N χ i x₀) : χ.1 i x₀ ≠ 1 := fun h => by
  have := m.ho
  rw [h, orderOf_one] at this
  omega
theorem OrderFiveMarking.ne2 (m : OrderFiveMarking A N χ i x₀) : χ.1 i x₀ * χ.1 i x₀ ≠ 1 := fun h => by
  have d : orderOf (χ.1 i x₀) ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact h)
  rw [m.ho] at d
  omega
theorem OrderFiveMarking.mem (m : OrderFiveMarking A N χ i x₀) (a : Γ) : a⁻¹ * i * a ∈ N ⊓ A :=
  ⟨m.nN.conj_mem' i m.hi.1 a, m.nA.conj_mem' i m.hi.2 a⟩
theorem OrderFiveMarking.conj (m : OrderFiveMarking A N χ i x₀) (a : Γ) (y : X) : χ.1 (a⁻¹ * i * a) y = χ.1 i (a • y) :=
  cocycle_conj_of_normal_fix χ m.nA m.fx a m.hi.2 y
theorem OrderFiveMarking.to (m : OrderFiveMarking A N χ i x₀) (x : X) : ∃ a : Γ, a • x = x₀ := by
  obtain ⟨a, -, h⟩ := m.tr.2 x x₀
  exact ⟨a, h⟩

theorem OrderFiveMarking.reg (m : OrderFiveMarking A N χ i x₀) (c : Coc Γ X) (hc : ∀ t ∈ N ⊓ A, ∀ y, c.1 t y = χ.1 t y) : c.Reg A := by
  intro x y h
  obtain ⟨a, ha⟩ := m.to x
  have e := h _ (m.mem a).2
  rw [hc _ (m.mem a), hc _ (m.mem a), m.conj, m.conj, ha] at e
  have : a • y = x₀ := by
    by_contra hne
    exact m.ne1 (e.trans (m.h1 _ hne))
  exact MulAction.injective a (ha.trans this.symm)

theorem OrderFiveMarking.pair (m : OrderFiveMarking A N χ i x₀) (c : Coc Γ X) (hc : ∀ t ∈ N ⊓ A, ∀ y, c.1 t y = χ.1 t y) {x y x' y' : X}
    (n : x ≠ y) (n' : x' ≠ y') (h : ∀ t ∈ A, (c.prod χ⁻¹).1 t (x, y) = (c.prod χ⁻¹).1 t (x', y')) : x = x' ∧ y = y' := by
  have key : ∀ a : Γ, χ.1 i (a • x) * (χ.1 i (a • y))⁻¹ = χ.1 i (a • x') * (χ.1 i (a • y'))⁻¹ := fun a => by
    have e : c.1 (a⁻¹ * i * a) x * (χ.1 (a⁻¹ * i * a) y)⁻¹ = c.1 (a⁻¹ * i * a) x' * (χ.1 (a⁻¹ * i * a) y')⁻¹ :=
      h _ (m.mem a).2
    have q : ∀ y, c.1 (a⁻¹ * i * a) y = χ.1 i (a • y) := fun y => (hc _ (m.mem a) y).trans (m.conj a y)
    simpa only [q, m.conj] using e
  constructor
  · obtain ⟨a, ha⟩ := m.to x
    have hy : a • y ≠ x₀ := fun e => n (MulAction.injective a (ha.trans e.symm))
    exact MulAction.injective a (ha.trans (pick (χ.1 i) m.h1 m.ne1 m.ne2 ha hy (key a)).symm)
  · obtain ⟨a, ha⟩ := m.to y
    have hy : a • x ≠ x₀ := fun e => n (MulAction.injective a (e.trans ha.symm))
    have k : χ.1 i (a • y) * (χ.1 i (a • x))⁻¹ = χ.1 i (a • y') * (χ.1 i (a • x'))⁻¹ := by
      simpa only [mul_inv_rev, inv_inv] using congrArg (·⁻¹) (key a)
    exact MulAction.injective a (ha.trans (pick (χ.1 i) m.h1 m.ne1 m.ne2 ha hy k).symm)

theorem off_orbit {p : X × X} (hp : p.1 ≠ p.2) (u : MulAction.orbit Γ p) : u.1.1 ≠ u.1.2 := by
  obtain ⟨u, g, rfl⟩ := u
  exact fun e => hp (MulAction.injective g e)

variable {S : Sys Γ}

theorem main [Finite X] (E : Eig) (hB : S.Base) {e : Coc Γ X} (he : S.Adm e) (hχ : S.Adm χ) (hN : N ∈ S.Lv) (hK : e.Kill N)
    (m : OrderFiveMarking S.A N χ i x₀) : S.Ok (e * χ) ∧ S.Ok χ ∧ ∃ o₀ : MulAction.orbitRel.Quotient Γ (X × X),
      (∀ o, o ≠ o₀ → S.Ok (((e * χ).prod χ⁻¹).orb o.out)) ∧
      ∀ g, (((e * χ).prod χ⁻¹).orb o₀.out).ch g = e.ch g := by
  obtain ⟨N', hN', hK'⟩ := hχ.2.2
  have hNN : N ⊓ N' ∈ S.Lv := ((hB.2.2.2.2.2.1 N hN).2.2 N' hN')
  have kc : ∀ t ∈ N ⊓ S.A, ∀ y, (e * χ).1 t y = χ.1 t y := fun t ht y => by
    rw [Coc.mul_ap, (hK t ht.1 y).2, one_mul]
  have kill : (e * χ).Kill (N ⊓ N') := fun n hn x =>
    ⟨(hK n hn.1 x).1, by rw [Coc.mul_ap, (hK n hn.1 x).2, (hK' n hn.2 x).2, one_mul]⟩
  have ok1 : S.Ok (e * χ) := ⟨⟨inferInstance, m.fx, _, hNN, kill⟩, m.tr, m.reg _ kc⟩
  have ok2 : S.Ok χ := ⟨hχ, m.tr, m.reg _ fun _ _ _ => rfl⟩
  refine ⟨ok1, ok2, Quotient.mk (MulAction.orbitRel Γ (X × X)) (x₀, x₀), fun o ho => ?_, fun g => ?_⟩
  · have hp : o.out.1 ≠ o.out.2 := fun q => ho <| by
      obtain ⟨a, ha⟩ := m.to o.out.1
      rw [← Quotient.out_eq o]
      refine Quotient.sound ?_
      refine MulAction.orbitRel_apply.2 ⟨a⁻¹, ?_⟩
      refine Prod.ext ?_ ?_
      · show a⁻¹ • x₀ = _
        rw [← ha, inv_smul_smul]
      · show a⁻¹ • x₀ = _
        rw [← ha, inv_smul_smul, q]
    refine ⟨⟨inferInstance, fun a ha u => Subtype.ext (show a • u.1 = u.1 from Prod.ext (m.fx a ha _) (m.fx a ha _)), _, hNN,
      fun n hn u => ⟨Subtype.ext (show n • u.1 = u.1 from Prod.ext (kill n hn _).1 (kill n hn _).1), ?_⟩⟩, ?_, ?_⟩
    · show (e * χ).1 n u.1.1 * (χ.1 n u.1.2)⁻¹ = 1
      rw [(kill n hn _).2, (hK' n hn.2 _).2, inv_one, one_mul]
    · exact ⟨⟨⟨o.out, MulAction.mem_orbit_self _⟩⟩, fun u v => by
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Γ u v
        exact ⟨g, trivial, hg⟩⟩
    · intro u v h
      have := m.pair _ kc (off_orbit hp u) (off_orbit hp v) (fun t ht => h t ht)
      exact Subtype.ext (Prod.ext this.1 this.2)
  · set o₀ := Quotient.mk (MulAction.orbitRel Γ (X × X)) (x₀, x₀) with ho₀
    have hd : o₀.out.1 = o₀.out.2 := by
      have : o₀.out ∈ MulAction.orbit Γ ((x₀, x₀) : X × X) :=
        MulAction.orbitRel_apply.1 (Quotient.mk_out (s := MulAction.orbitRel Γ (X × X)) (x₀, x₀))
      obtain ⟨g, hg⟩ := this
      rw [← hg]
      rfl
    have hx : Finite (MulAction.orbit Γ o₀.out) := inferInstance
    have tr1 : Trs (MulAction.orbit Γ o₀.out) (⊤ : Subgroup Γ) := ⟨⟨⟨o₀.out, MulAction.mem_orbit_self _⟩⟩, fun u v => by
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Γ u v
      exact ⟨g, trivial, hg⟩⟩
    refine ((E.2 Γ _ _ g).2.2.2.2.2.1 X e).2 ⟨o₀.out, MulAction.mem_orbit_self _⟩ o₀.out.1 tr1 m.tr ?_ ?_
    · ext h
      rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff]
      constructor
      · intro q
        exact congrArg Prod.fst (congrArg Subtype.val q)
      · intro q
        refine Subtype.ext (Prod.ext q ?_)
        show h • o₀.out.2 = _
        rw [← hd, q, hd]
    · intro h _
      show (e * χ).1 h o₀.out.1 * (χ.1 h o₀.out.2)⁻¹ = e.1 h o₀.out.1
      rw [← hd, Coc.mul_ap, mul_inv_cancel_right]
end SolubleTowers.MarkedCocycles
end
end
