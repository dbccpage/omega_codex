import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.PoitouTateTame.TameRelation
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
noncomputable section
open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement ArtinSoluble ArtinSoluble.PoitouTate₃
namespace ArtinGaloisProofs.TamePoitouTateOrthogonality

theorem card_quot_range {X : Type} [AddCommGroup X] [Finite X] (T : X →+ X) :
    Nat.card (X ⧸ T.range) = Nat.card T.ker := by
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup T.range
  have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup T.ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange T).toEquiv] at h2
  have := h1.symm.trans h2
  rw [mul_comm] at this
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos this

section
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {F : Fld} {ι : Type} {Q : ArtinGalois.Newton.FrobeniusTameData ι}

theorem loc_zero {M : Type} [AddCommGroup M] (hF : FiniteDimensional ℚ F) (hM : ∀ v : M, p ^ m • v = 0)
    (hQ : Q.Ok p m F) (i : ι) (σ : GQ → M →+ M) (hσ1 : ∀ v, σ 1 v = v)
    (hσI : ∀ g ∈ Ine (Q.P i) ⊓ Gal F, ∀ v, σ g v = v)
    (x : PoitouTate₃.GreenbergWiles₃.Loc ((chosenPlace hQ i).D ⊓ Gal F) σ) (h1 : x.1 ⟨Q.φ i, frob_D' hF hQ i⟩ = 0)
    (h2 : x.1 ⟨Q.τ i, tau_D hQ i⟩ = 0) : x = 0 := by
  obtain ⟨G', z, -, e⟩ := PoitouTate₃.GreenbergWiles₃.exists_z1 x.2
  have e' : ∀ g (hg : g ∈ (chosenPlace hQ i).D ⊓ Gal F), G' g = x.1 ⟨g, hg⟩ := fun g hg => congrFun e ⟨g, hg⟩
  have := (vanish_gen hF hM hQ i σ hσ1 hσI G' z).2.2 (by rw [e' _ (frob_D' hF hQ i)]; exact h1)
    (by rw [e' _ (tau_D hQ i)]; exact h2)
  apply Subtype.ext
  funext g
  show x.1 g = 0
  rw [← e' g.1 g.2]
  exact this g.1 g.2

theorem finite_loc' {M : Type} [AddCommGroup M] [Finite M] (hF : FiniteDimensional ℚ F) (hM : ∀ v : M, p ^ m • v = 0)
    (hQ : Q.Ok p m F) (i : ι) (σ : GQ → M →+ M) (hσ1 : ∀ v, σ 1 v = v)
    (hσI : ∀ g ∈ Ine (Q.P i) ⊓ Gal F, ∀ v, σ g v = v) : Finite (PoitouTate₃.GreenbergWiles₃.Loc ((chosenPlace hQ i).D ⊓ Gal F) σ) := by
  refine Finite.of_injective (fun x : PoitouTate₃.GreenbergWiles₃.Loc ((chosenPlace hQ i).D ⊓ Gal F) σ =>
    (x.1 ⟨Q.φ i, frob_D' hF hQ i⟩, x.1 ⟨Q.τ i, tau_D hQ i⟩)) fun x y hxy => ?_
  simp only [Prod.mk.injEq] at hxy
  have := loc_zero hF hM hQ i σ hσ1 hσI (x - y) (by simp [hxy.1]) (by simp [hxy.2])
  exact sub_eq_zero.1 this

theorem unr_of_tau {M : Type} [AddCommGroup M] (hF : FiniteDimensional ℚ F) (hM : ∀ v : M, p ^ m • v = 0)
    (hQ : Q.Ok p m F) (i : ι) (σ : GQ → M →+ M) (hσ1 : ∀ v, σ 1 v = v)
    (hσI : ∀ g ∈ Ine (Q.P i) ⊓ Gal F, ∀ v, σ g v = v)
    (x : PoitouTate₃.GreenbergWiles₃.Loc ((chosenPlace hQ i).D ⊓ Gal F) σ) (h2 : x.1 ⟨Q.τ i, tau_D hQ i⟩ = 0) :
    x.1 ∈ PoitouTate₃.GreenbergWiles₃.Z (PoitouTate₃.GreenbergWiles₃.fil ((chosenPlace hQ i).D ⊓ Gal F) (chosenPlace hQ i).I) (PoitouTate₃.GreenbergWiles₃.res _ σ) := by
  obtain ⟨G', z, -, e⟩ := PoitouTate₃.GreenbergWiles₃.exists_z1 x.2
  have e' : ∀ g (hg : g ∈ (chosenPlace hQ i).D ⊓ Gal F), G' g = x.1 ⟨g, hg⟩ := fun g hg => congrFun e ⟨g, hg⟩
  have hI := (vanish_gen hF hM hQ i σ hσ1 hσI G' z).2.1
  refine ⟨x.2.1, PoitouTate₃.GreenbergWiles₃.ev_fil.2 ⟨(PoitouTate₃.GreenbergWiles₃.ev_fil.1 x.2.2).1, fun g hg => ?_⟩⟩
  obtain ⟨k, hk⟩ := hI g.1 ⟨hg, g.2.2⟩
  rw [← e' g.1 g.2, hk, e' _ (tau_D hQ i), h2, smul_zero]

variable {X : Type} [AddCommGroup X] {a : GQ → X →+ X}

theorem triv_I (hac : ArtinGalois.Newton.C1S F (fun P => (p : CharactersWithLocalConditions.Zb) ∈ P) a) (ha1 : ∀ x, a 1 x = x) (hQ : Q.Ok p m F) (i : ι) :
    Triv (ext1 (Gal F) a) (chosenPlace hQ i).I := fun j hj x => by
  by_cases hjU : j ∈ Gal F
  · exact action_trivial_on_inertia hac ha1 _ (hQ.max i).1 (hQ.max i).2 j ⟨hj, hjU⟩ x
  · simp [ext1, hjU]

theorem triv_I' (hac : ArtinGalois.Newton.C1S F (fun P => (p : CharactersWithLocalConditions.Zb) ∈ P) a) (ha1 : ∀ x, a 1 x = x) (hQ : Q.Ok p m F) (i : ι) :
    Triv (twistedDualAction p m (Gal F) a) (chosenPlace hQ i).I := fun j hj y => by
  by_cases hjU : j ∈ Gal F
  · exact twistedDualAction_eq_self_on_inertia hac ha1 _ (hQ.max i).1 (hQ.max i).2 ⟨hj, hjU⟩ y
  · have he : ArtinGalois.Newton.epm p m j = 1 := by
      rw [cyclotomicModPow_eq_toZModPow]
      have e2 : (ratCyclotomicCharacter p j : ℤ_[p]) = 1 := congrArg Units.val (Cheb.padicCyclotomicCharacter_inertia (char_ne hQ i) hj)
      rw [e2, map_one]
    have hj' : j⁻¹ ∉ Gal F := fun h => hjU (by simpa using inv_mem h)
    ext x
    simp [twistedDualAction, ext1, hj', he]

theorem count_q [Finite X] (hF : FiniteDimensional ℚ F) (hX : ∀ x : X, p ^ m • x = 0) (ha1 : ∀ x, a 1 x = x)
    (hmul : ∀ g ∈ Gal F, ∀ h ∈ Gal F, ∀ x, a (g * h) x = a g (a h x))
    (hac : ArtinGalois.Newton.C1S F (fun P => (p : CharactersWithLocalConditions.Zb) ∈ P) a) (hQ : Q.Ok p m F) (i : ι) (inv : InvMap GQ)
    (l : LocalDuality (ratCyclotomicCharacter p) ((chosenPlace hQ i).D ⊓ Gal F) inv) :
    (∀ y, ArtinSoluble.PoitouTate₃.Z1 (twistedDualAction p m (Gal F) a) ((chosenPlace hQ i).D ⊓ Gal F) y →
      (∀ w, ArtinSoluble.PoitouTate₃.Z1 (ext1 (Gal F) a) ((chosenPlace hQ i).D ⊓ Gal F) w → w (Q.τ i) = 0 →
        inv _ (cupOneOne (pair p m X) w y) = 0) → y (Q.τ i) = 0) ∧
    Nat.card (H0 (ext1 (Gal F) a) ((chosenPlace hQ i).D ⊓ Gal F)) ≤
      Nat.card {f : X →+ ZMod (p ^ m) // ∃ y, ArtinSoluble.PoitouTate₃.Z1 (twistedDualAction p m (Gal F) a) ((chosenPlace hQ i).D ⊓ Gal F) y ∧ y (Q.τ i) = f} := by
  classical
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  set D := (chosenPlace hQ i).D ⊓ Gal F with hD
  have hU := isOpen_gal hF
  have d0 := isDual (m := m) hF hX ha1 hmul hac
  have d := d0.mono (inf_le_right : D ≤ Gal F)
  obtain ⟨β, hβ⟩ := PoitouTate₃.GreenbergWiles₃.exists_pair l d
  have hτD := tau_D hQ i
  have hτI : Q.τ i ∈ Ine (Q.P i) ⊓ Gal F := (hQ.tame i).1
  let τD : D := ⟨Q.τ i, hτD⟩
  have hρ1 : ∀ v, ext1 (Gal F) a 1 v = v := fun v => by rw [ext1_of_mem (one_mem _), ha1]
  have hρI : ∀ g ∈ Ine (Q.P i) ⊓ Gal F, ∀ v, ext1 (Gal F) a g v = v :=
    action_trivial_on_inertia hac ha1 _ (hQ.max i).1 (hQ.max i).2
  have hρ'1 : ∀ v, twistedDualAction p m (Gal F) a 1 v = v := twistedDualAction_one ha1
  have hρ'I : ∀ g ∈ Ine (Q.P i) ⊓ Gal F, ∀ v, twistedDualAction p m (Gal F) a g v = v :=
    fun g hg => twistedDualAction_eq_self_on_inertia hac ha1 _ (hQ.max i).1 (hQ.max i).2 hg
  have hX' : ∀ f : X →+ ZMod (p ^ m), p ^ m • f = 0 := fun f => by ext; simp
  have : Finite (X →+ ZMod (p ^ m)) := DFunLike.finite _
  have finx := finite_loc' hF hX hQ i _ hρ1 hρI
  have finy := finite_loc' hF hX' hQ i _ hρ'1 hρ'I
  have fincob : Finite (PoitouTate₃.GreenbergWiles₃.cob D (ext1 (Gal F) a)).range :=
    Finite.of_surjective _ (AddMonoidHom.rangeRestrict_surjective (PoitouTate₃.GreenbergWiles₃.cob D (ext1 (Gal F) a)))
  let evx : PoitouTate₃.GreenbergWiles₃.Loc D (ext1 (Gal F) a) →+ X := AddMonoidHom.mk' (fun x => x.1 τD) fun _ _ => rfl
  let evy : PoitouTate₃.GreenbergWiles₃.Loc D (twistedDualAction p m (Gal F) a) →+ (X →+ ZMod (p ^ m)) := AddMonoidHom.mk' (fun x => x.1 τD) fun _ _ => rfl
  let γ := β.comp evx.ker.subtype
  have k1 := PoitouTate₃.GreenbergWiles₃.card_ker_pairing_mul_eq_card_ker_flip_mul γ
  have k1' : Nat.card γ.ker ≤ Nat.card (PoitouTate₃.GreenbergWiles₃.cob D (ext1 (Gal F) a)).range := by
    refine Nat.card_le_card_of_injective (fun x => ⟨x.1.1.1, (hβ.left x.1.1).1 fun y => ?_⟩) fun x y h => ?_
    · exact DFunLike.congr_fun x.2 y
    · have h' : x.1.1.1 = y.1.1.1 := by simpa using h
      exact Subtype.ext (Subtype.ext (Subtype.ext h'))
  have k2 : Nat.card (PoitouTate₃.GreenbergWiles₃.Loc D (twistedDualAction p m (Gal F) a)) = Nat.card evy.range * Nat.card evy.ker := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup evy.ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange evy).toEquiv]
  have k3 := PoitouTate₃.GreenbergWiles₃.card_cob (ρ := ext1 (Gal F) a) (H := D)
  have mx : PoitouTate₃.GreenbergWiles₃.Mod (PoitouTate₃.GreenbergWiles₃.fil D (chosenPlace hQ i).I) (p ^ m) (PoitouTate₃.GreenbergWiles₃.res D (ext1 (Gal F) a)) :=
    PoitouTate₃.GreenbergWiles₃.mod_res d.left (triv_I hac ha1 hQ i) hX
  obtain ⟨φ0, hφ0⟩ := PoitouTate₃.GreenbergWiles₃.exists_unram (w := chosenPlace hQ i) hU mx (fun _ => ()) (Filter.Eventually.of_forall fun _ _ => rfl)
  have k4 : Nat.card X ≤ Nat.card evx.ker := by
    refine Nat.card_le_card_of_surjective (fun u => u.1.1 φ0) fun v => ?_
    obtain ⟨h, hh, e, -⟩ := hφ0 v
    refine ⟨⟨⟨h, PoitouTate₃.GreenbergWiles₃.le_loc hh⟩, ?_⟩, e⟩
    show h τD = 0
    exact (PoitouTate₃.GreenbergWiles₃.ev_fil.1 hh.2).2 τD hτI.1
  obtain ⟨N0, hN0, hf⟩ := id hac
  let T : X →+ X := a (Q.φ i) - AddMonoidHom.id X
  have hRy : ∀ f ∈ evy.range, ∀ x, f (T x) = 0 := by
    rintro f ⟨y, rfl⟩ x
    obtain ⟨G', z, -, e⟩ := PoitouTate₃.GreenbergWiles₃.exists_z1 y.2
    have e' : ∀ g (hg : g ∈ D), G' g = y.1 ⟨g, hg⟩ := fun g hg => congrFun e ⟨g, hg⟩
    have tf := tame_fix hF hX' hQ i _ hρ'1 hρ'I (fun g hg h hh v => d.right.act.mul g hg h hh v) G' z
    rw [e' _ hτD] at tf
    have hx := DFunLike.congr_fun tf x
    simp only [twistedDualAction, AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulLeft,
      cyclotomicMod_eq_one_of_mem_decomposition hF hQ i (frob_D hF hQ i), one_mul, inv_inv, ext1_of_mem (frob_D' hF hQ i).2] at hx
    simp only [T, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, map_sub, sub_eq_zero]
    exact hx
  have kerH : ∀ x ∈ T.ker, x ∈ H0 (ext1 (Gal F) a) D := by
    intro x hx g hg
    have hx' : a (Q.φ i) x = x := by simpa [T, sub_eq_zero] using hx
    have hφ' : a (Q.φ i)⁻¹ x = x := by
      conv_lhs => rw [← hx']
      rw [← hmul _ (frob_D hF hQ i).2 _ (frob_D' hF hQ i).2, inv_mul_cancel, ha1]
    have hpow : ∀ k : ℕ, a ((Q.φ i)⁻¹ ^ k) x = x := fun k => by
      induction k with
      | zero => simpa using ha1 x
      | succ k ih => rw [pow_succ, hmul _ (pow_mem (frob_D hF hQ i).2 k) _ (frob_D hF hQ i).2, hφ', ih]
    obtain ⟨k, s, u, hs, hul, hu, e⟩ := LocalLiftingRing.B.exists_eq_inertia_mul_pow_mul (P := Q.P i) (k := F) hF (hQ.max i).1 (hQ.frob i) N0 hN0.1 g
      (mem_loc_iff (P := chosenPlace hQ i) |>.2 hg)
    have hau : a u x = x := by
      have := hf 1 (one_mem _) u ⟨hul.2, hu⟩
      rw [one_mul] at this
      rw [this, ha1]
    rw [ext1_of_mem hg.2, e, hmul _ ((Gal F).mul_mem hs.2 (pow_mem (frob_D hF hQ i).2 k)) _ hul.2, hau,
      hmul _ hs.2 _ (pow_mem (frob_D hF hQ i).2 k), hpow k]
    have := hρI s hs x
    rwa [ext1_of_mem hs.2] at this
  have : Finite ((X ⧸ T.range) →+ ZMod (p ^ m)) := DFunLike.finite _
  have k5 : Nat.card evy.range ≤ Nat.card (H0 (ext1 (Gal F) a) D) := by
    calc Nat.card evy.range ≤ Nat.card ((X ⧸ T.range) →+ ZMod (p ^ m)) := by
          refine Nat.card_le_card_of_injective (fun f => QuotientAddGroup.lift T.range f.1 (by
            rintro _ ⟨x, rfl⟩; exact hRy f.1 f.2 x)) fun f g h => Subtype.ext (AddMonoidHom.ext fun x => ?_)
          have := DFunLike.congr_fun h (QuotientAddGroup.mk x)
          simpa using this
      _ ≤ Nat.card (X ⧸ T.range) := card_hom_le
      _ = Nat.card T.ker := card_quot_range T
      _ ≤ Nat.card (H0 (ext1 (Gal F) a) D) :=
          Nat.card_le_card_of_injective (fun x => ⟨x.1, kerH x.1 x.2⟩) fun x y h => Subtype.ext (by simpa using h)
  have my : PoitouTate₃.GreenbergWiles₃.Mod (PoitouTate₃.GreenbergWiles₃.fil D (chosenPlace hQ i).I) (p ^ m) (PoitouTate₃.GreenbergWiles₃.res D (twistedDualAction p m (Gal F) a)) :=
    PoitouTate₃.GreenbergWiles₃.mod_res d.right (triv_I' hac ha1 hQ i) hX'
  have k6 : evy.ker ≤ γ.flip.ker := fun y hy => by
    refine AddMonoidHom.mem_ker.2 (AddMonoidHom.ext fun x => ?_)
    show β x.1 y = 0
    obtain ⟨G1, z1, -, e1⟩ := PoitouTate₃.GreenbergWiles₃.exists_z1 x.1.2
    obtain ⟨G2, z2, -, e2⟩ := PoitouTate₃.GreenbergWiles₃.exists_z1 y.2
    rw [hβ.eq x.1 y z1 z2 e1 e2]
    refine (l.eq_zero d.tors (z1.cup z2 d.equiv)).2 (PoitouTate₃.GreenbergWiles₃.bd2_of_unram hU (char_ne hQ i) d my ?_ ?_)
    · rw [e1]; exact unr_of_tau hF hX hQ i _ hρ1 hρI x.1 x.2
    · rw [e2]; exact unr_of_tau hF hX' hQ i _ hρ'1 hρ'I y hy
  have pU : 0 < Nat.card evx.ker := Nat.card_pos
  have pV : 0 < Nat.card evy.ker := Nat.card_pos
  have pC : 0 < Nat.card (PoitouTate₃.GreenbergWiles₃.cob D (ext1 (Gal F) a)).range := Nat.card_pos
  have hP : Nat.card γ.flip.ker * Nat.card evx.ker ≤ Nat.card evy.ker * Nat.card evx.ker := by
    calc Nat.card γ.flip.ker * Nat.card evx.ker = Nat.card γ.ker * Nat.card (PoitouTate₃.GreenbergWiles₃.Loc D (twistedDualAction p m (Gal F) a)) := k1.symm
      _ = Nat.card γ.ker * (Nat.card evy.range * Nat.card evy.ker) := by rw [k2]
      _ ≤ Nat.card (PoitouTate₃.GreenbergWiles₃.cob D (ext1 (Gal F) a)).range * (Nat.card evy.range * Nat.card evy.ker) :=
          Nat.mul_le_mul_right _ k1'
      _ ≤ Nat.card (PoitouTate₃.GreenbergWiles₃.cob D (ext1 (Gal F) a)).range * (Nat.card (H0 (ext1 (Gal F) a) D) * Nat.card evy.ker) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ k5)
      _ = Nat.card X * Nat.card evy.ker := by rw [← k3, mul_assoc]
      _ ≤ Nat.card evx.ker * Nat.card evy.ker := Nat.mul_le_mul_right _ k4
      _ = Nat.card evy.ker * Nat.card evx.ker := mul_comm _ _
  have heq : evy.ker = γ.flip.ker := AddSubgroup.eq_of_le_of_card_ge k6 (Nat.le_of_mul_le_mul_right hP pU)
  have hUR : Nat.card evx.ker ≤ Nat.card (PoitouTate₃.GreenbergWiles₃.cob D (ext1 (Gal F) a)).range * Nat.card evy.range := by
    have h1 : Nat.card evx.ker * Nat.card evy.ker ≤
        (Nat.card (PoitouTate₃.GreenbergWiles₃.cob D (ext1 (Gal F) a)).range * Nat.card evy.range) * Nat.card evy.ker := by
      calc Nat.card evx.ker * Nat.card evy.ker = Nat.card γ.flip.ker * Nat.card evx.ker := by rw [← heq, mul_comm]
        _ = Nat.card γ.ker * (Nat.card evy.range * Nat.card evy.ker) := by rw [← k1, k2]
        _ ≤ Nat.card (PoitouTate₃.GreenbergWiles₃.cob D (ext1 (Gal F) a)).range * (Nat.card evy.range * Nat.card evy.ker) :=
            Nat.mul_le_mul_right _ k1'
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h1 pV
  have hHR : Nat.card (H0 (ext1 (Gal F) a) D) ≤ Nat.card evy.range := by
    refine Nat.le_of_mul_le_mul_left ?_ pC
    rw [k3]; exact k4.trans hUR
  refine ⟨fun y hy horth => ?_, hHR.trans ?_⟩
  · let y' : PoitouTate₃.GreenbergWiles₃.Loc D (twistedDualAction p m (Gal F) a) := ⟨PoitouTate₃.GreenbergWiles₃.res D y, PoitouTate₃.GreenbergWiles₃.res_mem (J := ∅) hρ'1 hy (by simp)⟩
    have hy' : y' ∈ γ.flip.ker := by
      refine AddMonoidHom.mem_ker.2 (AddMonoidHom.ext fun x => ?_)
      show β x.1 y' = 0
      obtain ⟨G1, z1, -, e1⟩ := PoitouTate₃.GreenbergWiles₃.exists_z1 x.1.2
      rw [hβ.eq x.1 y' z1 hy e1 rfl]
      refine horth G1 z1 ?_
      rw [show G1 (Q.τ i) = x.1.1 τD from congrFun e1 τD]; exact x.2
    rw [← heq] at hy'
    exact hy'
  · refine Nat.card_le_card_of_injective (fun f => ⟨f.1, ?_⟩) fun f g h => Subtype.ext (by simpa using h)
    obtain ⟨y, hy⟩ := f.2
    obtain ⟨G', z, -, e⟩ := PoitouTate₃.GreenbergWiles₃.exists_z1 y.2
    exact ⟨G', z, by rw [← hy, show G' (Q.τ i) = y.1 τD from congrFun e τD]; rfl⟩
end
end ArtinGaloisProofs.TamePoitouTateOrthogonality
