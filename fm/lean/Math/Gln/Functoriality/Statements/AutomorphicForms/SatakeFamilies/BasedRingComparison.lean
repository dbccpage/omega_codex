import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality

theorem dict : CuspidalityInputs → BasedRingBasicLemmas → BasedRingDictionaryHolds := by
  intro kit _ F _ _ tr R _ M
  have d : DecompositionFacts F := kit.dec F
  have p : Pairing F := kit.pr F
  have l0 : SatakeFamilyIdentities₂ F := kit.l0 F
  have l3 : RankTwoSatakeIdentities F := kit.l3 F
  obtain ⟨o1, -, o3⟩ := kit.ops F
  obtain ⟨-, t2, -, -, t5, t6⟩ := kit.tena F tr
  have chT : ∀ c : Pl F → ℂ, IsUnitaryHeckeCharacter₂ c → IsTemperedAutomorphic (sing c) := fun c h => ⟨d.ofCusp _ h, (d.chr c h).1⟩
  have tri : IsTemperedAutomorphic (triv : Fam F) := by
    rw [← l0.sing1]
    exact chT _ o1
  have twT : ∀ (c : Pl F → ℂ) (a : Fam F), IsUnitaryHeckeCharacter₂ c → IsTemperedAutomorphic a →
      IsTemperedAutomorphic (tw c a) ∧ M.g (tw c a) = M.g (sing c) * M.g a := by
    intro c a h ha
    rw [l0.twE]
    exact ⟨(t2 _ _ (chT c h) ha).1, M.mul _ _ (chT c h) ha⟩
  have duT : ∀ a : Fam F, IsTemperedAutomorphic a → IsTemperedAutomorphic (dual a) := fun a h => ⟨d.dualA a h.1, l0.tempered_dual a h.2⟩
  have chrE : ∀ x, M.B.Char x ↔ ∃ c, IsUnitaryHeckeCharacter₂ c ∧ M.g (sing c) = x := by
    intro x
    constructor
    · rintro ⟨hx, hr⟩
      obtain ⟨a, ca, ta, rfl⟩ := (M.memC x).1 hx
      obtain ⟨n, -, ra⟩ := d.rankC a ca
      have A : IsTemperedAutomorphic a := ⟨d.ofCusp a ca, ta⟩
      have hn : n = 1 := by
        have := M.rk a n A ra
        rw [hr] at this
        exact_mod_cast this.symm
      subst hn
      obtain ⟨c, hc, ic⟩ := d.rank1 a A.1 ra
      exact ⟨c, hc, (M.inj _ _ (chT c hc) A).2 (l0.symm _ _ ic)⟩
    · rintro ⟨c, hc, rfl⟩
      refine ⟨(M.memC _).2 ⟨sing c, hc, (chT c hc).2, rfl⟩, ?_⟩
      have := M.rk _ 1 (chT c hc) (l0.rankS c)
      simpa using this
  have chr1 : ∀ c : Pl F → ℂ, IsUnitaryHeckeCharacter₂ c → (M.g (sing c) = 1 ↔ ∀ᶠ v in cofinite, c v = 1) := by
    intro c h
    rw [← M.one, M.inj _ _ (chT c h) tri]
    show (∀ᶠ v in cofinite, sing c v = triv v) ↔ _
    exact Filter.eventually_congr (Eventually.of_forall fun v => by simp [sing, triv])
  have chrM : ∀ c c' : Pl F → ℂ, IsUnitaryHeckeCharacter₂ c → IsUnitaryHeckeCharacter₂ c' → M.g (sing (c * c')) = M.g (sing c) * M.g (sing c') := by
    intro c c' h h'
    rw [← l0.singM, M.mul _ _ (chT c h) (chT c' h')]
  refine
    { cusp := ?_, pos := ?_, chr := chrE, chrT := ?_, chrM := chrM, chrP := ?_, chrI := ?_, chr1 := chr1,
      stw := ?_, hasC := ?_, adj := ?_, rank := ?_, tow := ?_ }
  · intro a ha
    constructor
    · intro h
      obtain ⟨b, cb, tb, e⟩ := (M.memC _).1 h
      exact d.isoC _ _ ((M.inj b a ⟨d.ofCusp b cb, tb⟩ ha).1 e) cb
    · intro h
      exact (M.memC _).2 ⟨a, h, ha.2, rfl⟩
  · intro a ha
    exact (M.memP _).2 ⟨a, ha, rfl⟩
  · intro c h
    exact ⟨chT c h, fun a ha => twT c a h ha⟩
  · intro c n h
    induction n with
    | zero =>
      have e : c ^ 0 = fun _ : Pl F => (1 : ℂ) := by
        funext v
        simp
      rw [e, l0.sing1, M.one, pow_zero]
    | succ n ih =>
      rw [pow_succ, pow_succ, chrM _ _ ((d.chr c h).2.2.2 n) h, ih]
  · intro c h
    rw [← l0.dualS, M.du _ (chT c h)]
  · intro a ha
    constructor
    · rintro ⟨η, hη, h1, h2⟩
      obtain ⟨c, hc, rfl⟩ := (chrE _).1 hη
      obtain ⟨t, e⟩ := twT c a hc ha
      exact ⟨c, ⟨hc, fun h => h1 ((chr1 c hc).2 h)⟩, (M.inj _ _ t ha).1 (e.trans h2)⟩
    · rintro ⟨c, ⟨hc, hn⟩, hi⟩
      obtain ⟨t, e⟩ := twT c a hc ha
      exact ⟨M.g (sing c), (chrE _).2 ⟨c, hc, rfl⟩, fun h => hn ((chr1 c hc).1 h),
        e.symm.trans ((M.inj _ _ t ha).2 hi)⟩
  · intro a ha
    constructor
    · rintro ⟨χ, hχ, h⟩
      obtain ⟨c, hc, rfl⟩ := (chrE _).1 hχ
      rw [M.ip _ _ (chT c hc) ha] at h
      exact ⟨c, (p.occ (sing c) a hc ha.1).2 (by exact_mod_cast h)⟩
    · rintro ⟨c, h⟩
      have hc : IsUnitaryHeckeCharacter₂ c := h.1
      refine ⟨M.g (sing c), (chrE _).2 ⟨c, hc, rfl⟩, ?_⟩
      rw [M.ip _ _ (chT c hc) ha]
      exact_mod_cast (p.occ (sing c) a hc ha.1).1 h
  · intro a ca ta
    have A : IsTemperedAutomorphic a := ⟨d.ofCusp a ca, ta⟩
    have H := (t2 a a A A).2
    obtain ⟨x1, x2, -⟩ := p.adj a ca H.1
    have tt : IsTemperedFamily₂ (triv + ad a) := l0.tempered_of_iso₃ _ _ x2 H.2
    have D : IsTemperedAutomorphic (ad a) := ⟨x1, ((l0.tempered_add_iff _ _).1 tt).2⟩
    refine ⟨D, ?_⟩
    rw [← M.du a A, ← M.mul a (dual a) A (duT a A), ← l0.homE,
      (M.inj (hom a a) (triv + ad a) H ⟨d.add _ _ tri.1 x1, tt⟩).2 x2, M.add _ _ tri D, M.one]
  · intro a n ha
    constructor
    · intro h
      obtain ⟨m, rm⟩ := d.rankA a ha.1
      have hm : m = n := by
        have := M.rk a m ha rm
        rw [h] at this
        exact_mod_cast this.symm
      exact hm ▸ rm
    · exact M.rk a n ha
  · intro α β c
    obtain ⟨-, hω, -, h0⟩ := o3 _ c
    have cw : IsUnitaryHeckeCharacter₂ (α * β) := by
      have e : (fun v => (two α β v).prod) = α * β := by
        funext v
        simp [two]
      rw [← e]
      exact hω
    have r2 : Rank (two α β) 2 := Eventually.of_forall fun v => by simp [two]
    have tp : IsTemperedAutomorphic (two α β) := ⟨d.ofCusp _ c, t5 _ 2 c r2 (by norm_num)⟩
    have tω := chT _ cw
    have S : ∀ k, IsTemperedAutomorphic (sym α β k) := fun k => t6 α β k c
    refine ⟨cw, tp, (M.memC _).2 ⟨_, c, tp.2, rfl⟩, (M.memC _).2 ⟨_, cw, tω.2, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := M.rk _ 2 tp r2
      simpa using this
    · have := M.rk _ 1 tω (l0.rankS _)
      simpa using this
    · have nz : ∀ᶠ v in cofinite, 0 ∉ two α β v := h0.mono fun v h => h.1
      have i := (l3.adj α β nz).2.1
      have e := twT _ _ cw (duT _ tp)
      rw [← M.du _ tp, mul_comm, ← e.2]
      exact (M.inj _ _ e.1 tp).2 i
    · show M.g (sym α β 0) = 1
      rw [l3.s0, M.one]
    · show M.g (sym α β 1) = _
      rw [l3.s1]
    · intro k
      show M.g (two α β) * M.g (sym α β (k + 1)) =
        M.g (sym α β (k + 2)) + M.g (sing (α * β)) * M.g (sym α β k)
      have e := twT (α * β) _ cw (S k)
      rw [← M.mul _ _ tp (S _), l3.cg, M.add _ _ (S _) e.1, e.2]
    · intro k
      exact (M.memP _).2 ⟨_, S k, rfl⟩

end TransferCuspidality
