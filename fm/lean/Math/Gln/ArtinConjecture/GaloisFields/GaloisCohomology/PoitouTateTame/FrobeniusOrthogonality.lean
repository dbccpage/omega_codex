import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.PoitouTateTame.UnramifiedAnnihilator
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
noncomputable section
open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement ArtinSoluble ArtinSoluble.PoitouTate₃
namespace ArtinGaloisProofs.TamePoitouTateOrthogonality

theorem val_add_smul {X : Type} [AddCommGroup X] {n : ℕ} [NeZero n] {e : X} (he : n • e = 0) (a b : ZMod n) :
    (a + b).val • e = a.val • e + b.val • e := by
  rw [ZMod.val_add, ← nsmul_eq_mod_nsmul _ he, add_smul]

theorem val_one_smul {X : Type} [AddCommGroup X] {n : ℕ} [NeZero n] {e : X} (he : n • e = 0) :
    (1 : ZMod n).val • e = e := by
  rw [ZMod.val_one_eq_one_mod, ← nsmul_eq_mod_nsmul _ he, one_smul]

theorem hom_zmod {n : ℕ} [NeZero n] (f : ZMod n →+ ZMod n) (c : ZMod n) : f c = c * f 1 := by
  have : c = c.val • (1 : ZMod n) := by rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  conv_lhs => rw [this]
  rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]

theorem z2_nsmul' {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M] {α : G → M →+ M} {H : Subgroup G}
    {c : G → G → M} (hc : Z2 α H c) (n : ℕ) : Z2 α H (n • c) := by
  induction n with
  | zero => simpa using Z2.zero
  | succ n ih => simpa [succ_nsmul] using ih.add hc

theorem bd2_nsmul {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M] {α : G → M →+ M} {H : Subgroup G}
    {c : G → G → M} (hc : IsContinuousCoboundary2 α H c) (n : ℕ) : IsContinuousCoboundary2 α H (n • c) := by
  induction n with
  | zero => simpa using IsContinuousCoboundary2.zero
  | succ n ih => simpa [succ_nsmul] using ih.add hc

def a0 (p m : ℕ) : GQ → ZMod (p ^ m) →+ ZMod (p ^ m) := fun _ => AddMonoidHom.id _

theorem ext1_a0 {p m : ℕ} (U : Subgroup GQ) (g : GQ) (v : ZMod (p ^ m)) : ext1 U (a0 p m) g v = v := by
  by_cases h : g ∈ U <;> simp [ext1, h, a0]

section
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {F : Fld} {ι : Type} {Q : ArtinGalois.Newton.FrobeniusTameData ι}

theorem unramifiedCochain_outside_p (hF : FiniteDimensional ℚ F) : ArtinGalois.Newton.C1S F (fun P => (p : CharactersWithLocalConditions.Zb) ∈ P) (a0 p m) :=
  ⟨F, ⟨hF, ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩, fun _ _ _ => inf_le_right⟩,
    fun _ _ _ _ => rfl⟩

theorem twistedDualAction_a0 (hF : FiniteDimensional ℚ F) (hQ : Q.Ok p m F) (i : ι) {g : GQ} (hg : g ∈ (chosenPlace hQ i).D ⊓ Gal F)
    (f : ZMod (p ^ m) →+ ZMod (p ^ m)) : twistedDualAction p m (Gal F) (a0 p m) g f = f := by
  ext x; simp [twistedDualAction, ext1_a0, cyclotomicMod_eq_one_of_mem_decomposition hF hQ i hg]

theorem exists_ram (hF : FiniteDimensional ℚ F) (hQ : Q.Ok p m F) (i : ι) (inv : InvMap GQ)
    (l : LocalDuality (ratCyclotomicCharacter p) ((chosenPlace hQ i).D ⊓ Gal F) inv) :
    ∃ y, ArtinSoluble.PoitouTate₃.Z1 (twistedDualAction p m (Gal F) (a0 p m)) ((chosenPlace hQ i).D ⊓ Gal F) y ∧ y (Q.τ i) = AddMonoidHom.id _ := by
  classical
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h0 : ∀ x : ZMod (p ^ m), p ^ m • x = 0 := fun x => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hc := (count_q (X := ZMod (p ^ m)) (a := a0 p m) hF h0 (fun _ => rfl) (fun _ _ _ _ _ => rfl) (unramifiedCochain_outside_p hF) hQ i
    inv l).2
  by_contra hn
  have : Finite (ZMod (p ^ m) →+ ZMod (p ^ m)) := DFunLike.finite _
  have h1 := Finite.card_subtype_lt (p := fun f : ZMod (p ^ m) →+ ZMod (p ^ m) =>
    ∃ y, ArtinSoluble.PoitouTate₃.Z1 (twistedDualAction p m (Gal F) (a0 p m)) ((chosenPlace hQ i).D ⊓ Gal F) y ∧ y (Q.τ i) = f) (x := AddMonoidHom.id _) hn
  have h2 : Nat.card (H0 (ext1 (Gal F) (a0 p m)) ((chosenPlace hQ i).D ⊓ Gal F)) = Nat.card (ZMod (p ^ m)) := by
    rw [show H0 (ext1 (Gal F) (a0 p m)) ((chosenPlace hQ i).D ⊓ Gal F) = Set.univ from
      Set.eq_univ_of_forall fun v g _ => ext1_a0 _ g v]
    exact Nat.card_univ
  have h3 : Nat.card (ZMod (p ^ m) →+ ZMod (p ^ m)) ≤ Nat.card (ZMod (p ^ m)) := card_hom_le
  omega

variable {X : Type} [AddCommGroup X] {a : GQ → X →+ X}

theorem perp_phi [Finite X] (hF : FiniteDimensional ℚ F) (hX : ∀ x : X, p ^ m • x = 0) (ha1 : ∀ x, a 1 x = x)
    (hmul : ∀ g ∈ Gal F, ∀ h ∈ Gal F, ∀ x, a (g * h) x = a g (a h x))
    (hac : ArtinGalois.Newton.C1S F (fun P => (p : CharactersWithLocalConditions.Zb) ∈ P) a) (hQ : Q.Ok p m F) (i : ι) (E : AddSubgroup X)
    (hE : ∀ x ∈ E, ∀ g ∈ loc F (Q.P i), a g x = x) (inv : InvMap GQ)
    (l : LocalDuality (ratCyclotomicCharacter p) ((chosenPlace hQ i).D ⊓ Gal F) inv)
    (h' : GQ → (X →+ ZMod (p ^ m))) (hh : ArtinSoluble.PoitouTate₃.Z1 (twistedDualAction p m (Gal F) a) (Gal F) h')
    (hun : ∀ g ∈ Ine (Q.P i) ⊓ Gal F, h' g = 0)
    (horth : ∀ w ∈ TameLocalCocycles (a := a) hQ i E, inv _ (cupOneOne (pair p m X) w h') = 0) :
    ∀ e ∈ E, h' (Q.φ i) e = 0 := by
  classical
  intro e he
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  set D := (chosenPlace hQ i).D ⊓ Gal F with hD
  have hU := isOpen_gal hF
  have h0 : ∀ x : ZMod (p ^ m), p ^ m • x = 0 := fun x => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have d := (isDual (m := m) hF hX ha1 hmul hac).mono (inf_le_right : D ≤ Gal F)
  have d0 := (isDual (m := m) (X := ZMod (p ^ m)) (a := a0 p m) hF h0 (fun _ => rfl) (fun _ _ _ _ _ => rfl)
    (unramifiedCochain_outside_p hF)).mono (inf_le_right : D ≤ Gal F)
  obtain ⟨yr, hyr, hyrτ⟩ := exists_ram hF hQ i inv l
  let r : GQ → ZMod (p ^ m) := fun g => yr g 1
  have hyrD : ∀ g ∈ D, ∀ h ∈ D, yr (g * h) = yr g + yr h := fun g hg h hh => by
    rw [hyr.2 g hg h hh, twistedDualAction_a0 hF hQ i hg]
  let w : GQ → X := fun g => (r g).val • e
  have heE : ∀ g ∈ D, ext1 (Gal F) a g e = e := fun g hg => by
    rw [ext1_of_mem hg.2]; exact hE e he g ((mem_loc_iff (P := chosenPlace hQ i)).2 hg)
  have hw : w ∈ TameLocalCocycles (a := a) hQ i E := by
    refine ⟨⟨hyr.1.comp fun f => (f 1).val • e, fun g hg h hh => ?_⟩, ?_⟩
    · simp only [w, r]
      rw [hyrD g hg h hh, AddMonoidHom.add_apply, val_add_smul (hX e), map_nsmul, heE g hg]
    · simp only [w, r, hyrτ, AddMonoidHom.id_apply, val_one_smul (hX e)]
      exact he
  let χ : GQ → ZMod (p ^ m) := fun b => h' b e
  have hχ : ArtinSoluble.PoitouTate₃.Z1 (ext1 (Gal F) (a0 p m)) D χ := by
    refine ⟨hh.1.comp fun f => f e, fun g hg h hhD => ?_⟩
    simp only [χ, ext1_a0]
    rw [hh.2 g hg.2 h hhD.2, AddMonoidHom.add_apply]
    simp [twistedDualAction, cyclotomicMod_eq_one_of_mem_decomposition hF hQ i hg, ext1_of_mem (inv_mem hg.2), hE e he _ ((mem_loc_iff (P := chosenPlace hQ i)).2 (inv_mem hg))]
  have hχI : χ (Q.τ i) = 0 := by simp [χ, hun _ (hQ.tame i).1]
  have e1 : inv _ (cupOneOne (pair p m (ZMod (p ^ m))).flip yr χ) = 0 := by
    rw [← horth w hw]
    refine l.toIsInv.congr d.tors ((hyr.cup hχ d0.flip.equiv)) ((hw.1.cup (hh.mono inf_le_right) d.equiv))
      fun g hg h hhD => ?_
    simp only [cupOneOne, AddMonoidHom.flip_apply, pair, AddMonoidHom.eval_apply_apply]
    rw [hχ.2 g hg h hhD, ext1_a0, add_sub_cancel_left, hh.2 g hg.2 h hhD.2, add_sub_cancel_left]
    simp only [twistedDualAction, AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulLeft,
      cyclotomicMod_eq_one_of_mem_decomposition hF hQ i hg, one_mul, w, r, ext1_of_mem (inv_mem hg.2)]
    rw [map_nsmul, hE e he _ ((mem_loc_iff (P := chosenPlace hQ i)).2 (inv_mem hg)), map_nsmul, hom_zmod (yr g)]
    simp only [nsmul_eq_mul, ZMod.natCast_zmod_val, χ]
    ring
  have e2 : inv _ (cupOneOne (pair p m (ZMod (p ^ m))) χ yr) = 0 := by
    have hb := hχ.cup_flip hyr d0.equiv
    have := (l.eq_zero d0.tors ((hyr.cup hχ d0.flip.equiv).add (hχ.cup hyr d0.equiv))).2 hb
    rwa [l.add d0.tors (hyr.cup hχ d0.flip.equiv) (hχ.cup hyr d0.equiv), e1, zero_add] at this
  have my : PoitouTate₃.GreenbergWiles₃.Mod (PoitouTate₃.GreenbergWiles₃.fil D (chosenPlace hQ i).I) (p ^ m) (PoitouTate₃.GreenbergWiles₃.res D (twistedDualAction p m (Gal F) (a0 p m))) :=
    PoitouTate₃.GreenbergWiles₃.mod_res d0.right (triv_I' (unramifiedCochain_outside_p hF) (fun _ => rfl) hQ i) fun f => by ext; simp
  have hρ01 : ∀ v, ext1 (Gal F) (a0 p m) 1 v = v := fun v => ext1_a0 _ _ v
  have hρ0I : ∀ g ∈ Ine (Q.P i) ⊓ Gal F, ∀ v, ext1 (Gal F) (a0 p m) g v = v := fun g _ v => ext1_a0 _ _ v
  have hρ0'1 : ∀ v, twistedDualAction p m (Gal F) (a0 p m) 1 v = v := twistedDualAction_one (fun _ => rfl)
  have hρ0'I : ∀ g ∈ Ine (Q.P i) ⊓ Gal F, ∀ v, twistedDualAction p m (Gal F) (a0 p m) g v = v :=
    fun g hg => twistedDualAction_eq_self_on_inertia (unramifiedCochain_outside_p hF) (fun _ => rfl) _ (hQ.max i).1 (hQ.max i).2 hg
  have hX0' : ∀ f : ZMod (p ^ m) →+ ZMod (p ^ m), p ^ m • f = 0 := fun f => by ext; simp
  have horth0 : ∀ y'', ArtinSoluble.PoitouTate₃.Z1 (twistedDualAction p m (Gal F) (a0 p m)) D y'' → inv _ (cupOneOne (pair p m (ZMod (p ^ m))) χ y'') = 0 := by
    intro y'' hy''
    set c := y'' (Q.τ i) 1
    set u := y'' - c.val • yr
    have hu : ArtinSoluble.PoitouTate₃.Z1 (twistedDualAction p m (Gal F) (a0 p m)) D u := hy''.sub (z1_nsmul hyr c.val)
    have huτ : u (Q.τ i) = 0 := by
      ext
      simp only [u, c, Pi.sub_apply, Pi.smul_apply, AddMonoidHom.sub_apply, AddMonoidHom.nsmul_apply, hyrτ,
        AddMonoidHom.id_apply, AddMonoidHom.zero_apply]
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val, hom_zmod (y'' (Q.τ i))]
      ring
    have esplit : cupOneOne (pair p m (ZMod (p ^ m))) χ y'' =
        c.val • cupOneOne (pair p m (ZMod (p ^ m))) χ yr + cupOneOne (pair p m (ZMod (p ^ m))) χ u := by
      have e3 : y'' = c.val • yr + u := by simp [u]
      have e4 : cupOneOne (pair p m (ZMod (p ^ m))) χ (c.val • yr) = c.val • cupOneOne (pair p m (ZMod (p ^ m))) χ yr := by
        funext g h
        simp [cupOneOne, map_nsmul, ← nsmul_sub]
      conv_lhs => rw [e3]
      rw [cup_add_right, e4]
    have hb1 : IsContinuousCoboundary2 (tw (ratCyclotomicCharacter p) (ZMod (p ^ m))) D (cupOneOne (pair p m (ZMod (p ^ m))) χ yr) :=
      (l.eq_zero d0.tors (hχ.cup hyr d0.equiv)).1 e2
    have hb2 : IsContinuousCoboundary2 (tw (ratCyclotomicCharacter p) (ZMod (p ^ m))) D (cupOneOne (pair p m (ZMod (p ^ m))) χ u) := by
      let χL : PoitouTate₃.GreenbergWiles₃.Loc D (ext1 (Gal F) (a0 p m)) := ⟨PoitouTate₃.GreenbergWiles₃.res D χ, PoitouTate₃.GreenbergWiles₃.res_mem (J := ∅) hρ01 hχ (by simp)⟩
      let uL : PoitouTate₃.GreenbergWiles₃.Loc D (twistedDualAction p m (Gal F) (a0 p m)) := ⟨PoitouTate₃.GreenbergWiles₃.res D u, PoitouTate₃.GreenbergWiles₃.res_mem (J := ∅) hρ0'1 hu (by simp)⟩
      exact PoitouTate₃.GreenbergWiles₃.bd2_of_unram hU (char_ne hQ i) d0 my (unr_of_tau hF h0 hQ i _ hρ01 hρ0I χL hχI)
        (unr_of_tau hF hX0' hQ i _ hρ0'1 hρ0'I uL huτ)
    rw [esplit]
    exact (l.eq_zero d0.tors ((z2_nsmul' (hχ.cup hyr d0.equiv) c.val).add (hχ.cup hu d0.equiv))).2
      ((bd2_nsmul hb1 c.val).add hb2)
  obtain ⟨m0, hm0⟩ := l.one d0 hχ horth0
  have := hm0 (Q.φ i) (frob_D' hF hQ i)
  rw [ext1_a0, sub_self] at this
  exact this
end
end ArtinGaloisProofs.TamePoitouTateOrthogonality
