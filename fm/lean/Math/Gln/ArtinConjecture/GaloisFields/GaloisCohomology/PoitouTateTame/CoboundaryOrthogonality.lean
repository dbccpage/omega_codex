import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.PoitouTateTame.DualAction
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement ArtinSoluble ArtinSoluble.PoitouTate₃
namespace ArtinGaloisProofs.TamePoitouTateOrthogonality
theorem exists_on {O : Subgroup GQ} (hO : IsOpen (O : Set GQ)) : ∃ N : OpenNormalSubgroup GQ, (N : Subgroup GQ) ≤ O := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO (one_mem O)
  exact ⟨N, fun x hx => hN hx⟩

theorem mem_loc_iff {F : Fld} {P : QPlace} {g : GQ} : g ∈ loc F P.ideal ↔ g ∈ P.D ⊓ Gal F := by
  rw [QPlace.D_eq]; rfl

theorem isOpen_gal {F : Fld} (hF : FiniteDimensional ℚ F) : IsOpen ((Gal F : Subgroup GQ) : Set GQ) := by
  have := hF
  exact IntermediateField.fixingSubgroup_isOpen F

theorem exists_reps (p : ℕ) [Fact p.Prime] (F : Fld) (hF : FiniteDimensional ℚ F) (V : Finset (Ideal CharactersWithLocalConditions.Zb))
    (hV : ArtinGalois.Newton.PlP p F V) : ∃ (κ : Type) (_ : Fintype κ) (vp : κ → QPlace), (∀ k, (vp k).char = p) ∧
      (∀ k k', ∀ g ∈ Gal F, g • vp k = vp k' → k = k') ∧ (∀ w : QPlace, w.char = p → ∃ k, ∃ g ∈ Gal F, g • vp k = w) ∧
      ∀ P ∈ V, ∃ k, (vp k).ideal = P := by
  classical
  let PP := {w : QPlace // w.char = p}
  let r : Setoid PP := ⟨fun w w' => ∃ g ∈ Gal F, g • w.1 = w'.1,
    ⟨fun w => ⟨1, one_mem _, one_smul _ _⟩, fun ⟨g, hg, e⟩ => ⟨g⁻¹, inv_mem hg, by rw [← e, inv_smul_smul]⟩,
      fun ⟨g, hg, e⟩ ⟨h, hh, e'⟩ => ⟨h * g, mul_mem hh hg, by rw [mul_smul, e, e']⟩⟩⟩
  obtain ⟨w0, hw0⟩ := QPlace.exists_char_eq (Fact.out : p.Prime)
  let f : GQ → Quotient r := fun g => Quotient.mk r ⟨g⁻¹ • w0, by rw [QPlace.char_smul, hw0]⟩
  have hf : ∀ a b : GQ, (QuotientGroup.leftRel (Gal F)) a b → f a = f b := fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h
    refine Quotient.sound ⟨b⁻¹ * a, by simpa using inv_mem h, ?_⟩
    show (b⁻¹ * a) • (a⁻¹ • w0) = b⁻¹ • w0
    rw [← mul_smul, mul_assoc, mul_inv_cancel, mul_one]
  have := (Gal F).quotient_finite_of_isOpen (isOpen_gal hF)
  have : Finite (Quotient r) := by
    refine Finite.of_surjective (Quotient.lift f hf : GQ ⧸ Gal F → Quotient r) fun o => ?_
    induction o using Quotient.inductionOn with
    | h w =>
      obtain ⟨g, hg⟩ := QPlace.exists_smul_eq (v := w0) (w := w.1) (by rw [hw0, w.2])
      exact ⟨QuotientGroup.mk g⁻¹, Quotient.sound ⟨1, one_mem _, by simp [hg]⟩⟩
  let vpp : Quotient r → PP := fun o =>
    if h : ∃ w : PP, w.1.ideal ∈ V ∧ Quotient.mk r w = o then Classical.choose h else o.out
  have hvpp : ∀ o, Quotient.mk r (vpp o) = o := fun o => by
    by_cases h : ∃ w : PP, w.1.ideal ∈ V ∧ Quotient.mk r w = o
    · simp only [vpp, dif_pos h]; exact (Classical.choose_spec h).2
    · simp only [vpp, dif_neg h]; exact Quotient.out_eq o
  refine ⟨Quotient r, Fintype.ofFinite _, fun o => (vpp o).1, fun o => (vpp o).2, fun k k' g hg e => ?_, fun w hw => ?_,
    fun P hP => ?_⟩
  · rw [← hvpp k, ← hvpp k']; exact Quotient.sound ⟨g, hg, e⟩
  · obtain ⟨g, hg, e⟩ := Quotient.exact ((hvpp (Quotient.mk r ⟨w, hw⟩)))
    exact ⟨_, g, hg, e⟩
  · have hPm := hV.1 P hP
    let w : PP := ⟨⟨P, hPm.1⟩, QPlace.char_eq_of_mem (Fact.out : p.Prime) hPm.2⟩
    have h : ∃ w' : PP, w'.1.ideal ∈ V ∧ Quotient.mk r w' = Quotient.mk r w := ⟨w, hP, rfl⟩
    refine ⟨Quotient.mk r w, ?_⟩
    simp only [vpp, dif_pos h]
    obtain ⟨h1, h2⟩ := Classical.choose_spec h
    obtain ⟨g, hg, e⟩ := Quotient.exact h2
    have e' := congrArg QPlace.ideal e
    simp only [QPlace.smul_ideal] at e'
    exact hV.2 _ h1 P hP ⟨g, hg, e'.symm⟩

section dual
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {F : Fld} {X : Type} [AddCommGroup X] {a : GQ → X →+ X}

theorem isDual [Finite X] (hF : FiniteDimensional ℚ F) (hX : ∀ x : X, p ^ m • x = 0) (ha1 : ∀ x, a 1 x = x)
    (hmul : ∀ g ∈ Gal F, ∀ h ∈ Gal F, ∀ x, a (g * h) x = a g (a h x))
    (hac : ArtinGalois.Newton.C1S F (fun P => (p : CharactersWithLocalConditions.Zb) ∈ P) a) :
    IsDual (ratCyclotomicCharacter p) (Gal F) (ext1 (Gal F) a) (twistedDualAction p m (Gal F) a) (pair p m X) := by
  obtain ⟨N0, hN0, hf⟩ := hac
  obtain ⟨N1, hN1⟩ := exists_on (O := Gal F ⊓ Gal N0) (by rw [Subgroup.coe_inf]; exact (isOpen_gal hF).inter (isOpen_gal hN0.1))
  obtain ⟨N2, hN2⟩ := PoitouTate₃.Unram.exists_ker_eps p m
  have smr : ∀ g, ∀ j ∈ N1, ext1 (Gal F) a (g * j) = ext1 (Gal F) a g := fun g j hj => by
    have hj' := hN1 hj
    by_cases hg : g ∈ Gal F
    · rw [ext1_of_mem hg, ext1_of_mem (mul_mem hg hj'.1)]
      exact AddMonoidHom.ext fun x => congrFun (congrArg DFunLike.coe (hf g hg j hj')) x
    · have : g * j ∉ Gal F := fun h => hg (by simpa using mul_mem h (inv_mem hj'.1))
      simp [ext1, hg, this]
  have hinv : ∀ g ∈ Gal F, ∀ x, ext1 (Gal F) a g⁻¹ (ext1 (Gal F) a g x) = x := fun g hg x => by
    rw [ext1_of_mem hg, ext1_of_mem (inv_mem hg), ← hmul _ (inv_mem hg) _ hg, inv_mul_cancel, ha1]
  have epm1 : ∀ j ∈ N2, ArtinGalois.Newton.epm p m j = 1 := fun j hj => (hN2 j).1 hj
  refine ⟨⟨inferInstance, ⟨m, hX⟩, ⟨N1, smr⟩, ⟨fun x => by rw [ext1_of_mem (one_mem _), ha1],
    fun g hg h hh x => by rw [ext1_of_mem hg, ext1_of_mem hh, ext1_of_mem (mul_mem hg hh), hmul g hg h hh]⟩⟩,
    ⟨DFunLike.finite _, ⟨m, fun y => by ext x; simp⟩, ⟨N1 ⊓ N2, fun g j hj => ?_⟩, ⟨fun y => ?_, fun g hg h hh y => ?_⟩⟩,
    IsTorsionKilledByPow.zmod m, inferInstance, fun g hg x y => ?_, fun x hx => ?_, fun y hy => AddMonoidHom.ext hy⟩
  · have h1 : ArtinGalois.Newton.epm p m (g * j) = ArtinGalois.Newton.epm p m g := by
      rw [cyclotomicModPow_mul, epm1 j hj.2, mul_one]
    have h2 : ext1 (Gal F) a (g * j)⁻¹ = ext1 (Gal F) a g⁻¹ := by
      rw [mul_inv_rev, show j⁻¹ * g⁻¹ = g⁻¹ * (g * j⁻¹ * g⁻¹) by group]
      exact smr _ _ (N1.isNormal'.conj_mem _ (inv_mem hj.1) g)
    ext y x
    simp only [twistedDualAction, AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulLeft]
    rw [h1, h2]
  · ext x; simp [twistedDualAction, cyclotomicMod_eq_one, ext1_of_mem (one_mem (Gal F)), ha1]
  · ext x
    simp only [twistedDualAction, AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulLeft]
    rw [mul_inv_rev, ext1_of_mem (mul_mem (inv_mem hh) (inv_mem hg)), ext1_of_mem (inv_mem hh), ext1_of_mem (inv_mem hg),
      hmul _ (inv_mem hh) _ (inv_mem hg), cyclotomicModPow_mul, mul_assoc]
  · simp only [pair, AddMonoidHom.eval_apply_apply, twistedDualAction, AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp,
      Function.comp_apply, AddMonoidHom.coe_mulLeft, hinv g hg, tw, pmul_zmod]
    rfl
  · have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    exact eq_zero_of_hom hX x fun f => hx f

theorem action_trivial_on_inertia (hac : ArtinGalois.Newton.C1S F (fun P => (p : CharactersWithLocalConditions.Zb) ∈ P) a) (ha1 : ∀ x, a 1 x = x) (P : Ideal CharactersWithLocalConditions.Zb)
    (hP : P.IsMaximal) (hp : (p : CharactersWithLocalConditions.Zb) ∉ P) : ∀ g ∈ Ine P ⊓ Gal F, ∀ x, ext1 (Gal F) a g x = x := by
  intro g hg x
  obtain ⟨N, hN, hf⟩ := hac
  have hu : g ∈ Gal F ⊓ Gal N := ⟨hg.2, hN.2.2 P hP hp hg⟩
  have := hf 1 (one_mem _) g hu
  rw [one_mul] at this
  rw [ext1_of_mem hg.2, this, ha1]

theorem exists_ext_z1 (hF : FiniteDimensional ℚ F) (P : QPlace) (z : GQ → X)
    (hz : ArtinGalois.Newton.Z1 (loc F P.ideal) (fun g => a g) z ∧ ArtinGalois.Newton.IsLocallyConstantOnSubgroup (loc F P.ideal) z) :
    ∃ Z, ArtinSoluble.PoitouTate₃.Z1 (ext1 (Gal F) a) (P.D ⊓ Gal F) Z ∧ ∀ g ∈ P.D ⊓ Gal F, Z g = z g := by
  obtain ⟨N0, hN0, hf⟩ := hz.2
  obtain ⟨N, hN⟩ := exists_on (isOpen_gal hN0)
  obtain ⟨Z, hZs, hZ⟩ := PoitouTate₃.GreenbergWiles₃.exists_ext (H := P.D ⊓ Gal F) (J := ∅) (f := fun g => z g)
    (PoitouTate₃.GreenbergWiles₃.ev_fil.2 ⟨⟨N, fun j hj a => hf a.1 (mem_loc_iff.2 a.2) j.1 ⟨mem_loc_iff.2 j.2, hN hj⟩⟩, fun g hg => absurd hg (by simp)⟩)
  have e : ∀ g ∈ P.D ⊓ Gal F, Z g = z g := fun g hg => congrFun hZ ⟨g, hg⟩
  refine ⟨Z, ⟨hZs, fun g hg h hh => ?_⟩, e⟩
  rw [e _ (mul_mem hg hh), e g hg, e h hh, hz.1 g (mem_loc_iff.2 hg) h (mem_loc_iff.2 hh), ext1_of_mem hg.2]

theorem unramifiedCochain_of_cocycle {Y : Type} [AddCommGroup Y] (hF : FiniteDimensional ℚ F) (S : Ideal CharactersWithLocalConditions.Zb → Prop)
    (hS' : ∀ g ∈ Gal F, ∀ P : Ideal CharactersWithLocalConditions.Zb, S (g • P) ↔ S P) (ρ : GQ → Y →+ Y) (h : GQ → Y) (sm : ArtinSoluble.PoitouTate₃.IsContinuousCochain1 h)
    (cy : IsOneCocycleOn ρ (Gal F) h) (hv : ∀ P : Ideal CharactersWithLocalConditions.Zb, P.IsMaximal → ¬ S P → ∀ x ∈ Ine P ⊓ Gal F, h x = 0) :
    ArtinGalois.Newton.C1S F S h := by
  classical
  obtain ⟨N0, hN0⟩ := sm
  obtain ⟨N1, hN1⟩ := exists_on (O := Gal F) (isOpen_gal hF)
  let base : Subgroup GQ := ((N0 ⊓ N1 : OpenNormalSubgroup GQ) : Subgroup GQ)
  have hbase : ∀ x ∈ base, x ∈ N0 ∧ x ∈ N1 := fun x hx => hx
  let I : Set GQ := {x | x ∈ Gal F ∧ ∃ P : Ideal CharactersWithLocalConditions.Zb, P.IsMaximal ∧ ¬ S P ∧ x ∈ Ine P}
  let K : Subgroup GQ := Subgroup.closure ((base : Set GQ) ∪ I)
  have hKF : K ≤ Gal F := (Subgroup.closure_le _).2
    (Set.union_subset (fun x hx => hN1 (hbase x hx).2) fun x hx => hx.1)
  have hKh : ∀ k ∈ K, ∀ g ∈ Gal F, h (g * k) = h g := by
    intro k hk
    induction hk using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with hx | ⟨hxF, P, hP, hS, hxI⟩
      · intro g _; exact hN0 g x (hbase x hx).1
      · intro g hg; rw [cy g hg x hxF, hv P hP hS x ⟨hxI, hxF⟩, map_zero, add_zero]
    | one => intro g _; rw [mul_one]
    | mul x y hx hy ihx ihy => intro g hg; rw [← mul_assoc, ihy _ (mul_mem hg (hKF hx)), ihx g hg]
    | inv x hx ih =>
      intro g hg
      have := ih (g * x⁻¹) (mul_mem hg (inv_mem (hKF hx)))
      rw [inv_mul_cancel_right] at this
      exact this.symm
  have hKo : IsOpen (K : Set GQ) :=
    Subgroup.isOpen_mono (H₁ := base) (fun x hx => Subgroup.subset_closure (Or.inl hx)) (N0 ⊓ N1).isOpen'
  obtain ⟨N, hNf, hNK0⟩ := GQ.exists_field hKo
  have hNK : CharactersWithLocalConditions.Gal N = K := hNK0
  refine ⟨N, ⟨hNf, ⟨?_, ?_⟩, ?_⟩, fun g hg u hu => hKh u (hNK ▸ hu.2) g hg⟩
  · rw [← InfiniteGalois.fixedField_fixingSubgroup F, ← InfiniteGalois.fixedField_fixingSubgroup N]
    exact IntermediateField.fixedField_antitone (show Gal N ≤ Gal F from hNK ▸ hKF)
  · intro g hg k hk
    rw [hNK] at hk ⊢
    induction hk using Subgroup.closure_induction with
    | mem x hx =>
      apply Subgroup.subset_closure
      rcases hx with hx | ⟨hxF, P, hP, hS, hxI⟩
      · exact Or.inl ((N0 ⊓ N1).isNormal'.conj_mem x hx g)
      · refine Or.inr ⟨mul_mem (mul_mem hg hxF) (inv_mem hg), g • P,
          Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv GQ CharactersWithLocalConditions.Zb g), fun h => hS ((hS' g hg P).1 h), ?_⟩
        have := (QPlace.mem_I_smul (v := ⟨P, hP⟩) (g := g) (h := g * x * g⁻¹)).2 (by
          have hxI' : x ∈ (⟨P, hP⟩ : QPlace).I := hxI
          simpa [mul_assoc] using hxI')
        exact this
    | one => simp
    | mul x y _ _ ihx ihy => simpa [mul_assoc] using mul_mem ihx ihy
    | inv x _ ih => simpa [mul_assoc] using inv_mem ih
  · intro P hP hS x hx
    rw [hNK]
    exact Subgroup.subset_closure (Or.inr ⟨hx.2, P, hP, hS, hx.1⟩)
end dual

theorem relax' {G M M' A K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A] [AddCommGroup K] [Finite K] {p : ℕ} [Fact p.Prime]
    {ρ : G → M →+ M} {ρ' : G → M' →+ M'} {H : Subgroup G} {B : M →+ M' →+ A} {ε : G →* ℤ_[p]ˣ} {J : Set G}
    {ι : Type} [Fintype ι] {D : ι → Subgroup G} {inv : ι → InvMap G}
    (l : ∀ i, LocalDuality ε (D i) (inv i)) (le : ∀ i, D i ≤ H) (d : IsDual ε H ρ ρ' B)
    (W : ι → AddSubgroup (G → M)) (hW : ∀ i, ∀ w ∈ W i, Z1 ρ (D i) w) (T : (G → M') →+ K)
    (hT : ∀ h', Z1 ρ' H h' → (∀ j ∈ J, h' j = 0) → T h' = 0 → ∀ i, ∀ w ∈ W i, inv i A (cupOneOne B w h') = 0)
    (x : ι → G → M) (hx : ∀ i, Z1 ρ (D i) (x i))
    (h0 : ∀ h', Z1 ρ' H h' → (∀ j ∈ J, h' j = 0) → (∀ i, ∀ w ∈ W i, inv i A (cupOneOne B w h') = 0) →
      ∑ i, inv i A (cupOneOne B (x i) h') = 0) :
    ∃ y : ι → G → M, (∀ i, Z1 ρ (D i) (y i)) ∧ (∀ i, y i - x i ∈ W i) ∧
      ∀ h', Z1 ρ' H h' → (∀ j ∈ J, h' j = 0) → ∑ i, inv i A (cupOneOne B (y i) h') = 0 := by
  classical
  have := d.finiteA; have := d.cyclic; have := d.2.1
  let Xg : AddSubgroup (G → M') := .ofSub {h | Z1 ρ' H h ∧ ∀ j ∈ J, h j = 0} ⟨0, .zero, by simp⟩
    fun a ha b hb => ⟨ha.1.add hb.1.neg, fun j hj => by simp [ha.2 j hj, hb.2 j hj]⟩
  let Y : AddSubgroup (ι → G → M) := AddSubgroup.pi Set.univ W
  have e := fun i => (d.mono (le i)).equiv
  have zx : ∀ (h : Xg) i, Z1 ρ' (D i) h.1 := fun h i => h.2.1.mono (le i)
  have hyZ : ∀ y : Y, ∀ i, Z1 ρ (D i) (y.1 i) := fun y i => hW i _ (y.2 i (Set.mem_univ i))
  have inv0 : ∀ i (h : G → M'), inv i A (cupOneOne B 0 h) = 0 := fun i h => by
    have : cupOneOne B (0 : G → M) h = 0 := by funext a b; simp [cupOneOne]
    rw [this]; exact ((l i).eq_zero d.tors Z2.zero).2 IsContinuousCoboundary2.zero
  let β : Y →+ Xg →+ A := .mk' (fun y => .mk' (fun h => ∑ i, inv i A (cupOneOne B (y.1 i) h.1)) fun h k => by
    simp only [AddSubgroup.coe_add, cup_add_right,
      fun i => (l i).add d.tors ((hyZ y i).cup (zx h i) (e i)) ((hyZ y i).cup (zx k i) (e i)), Finset.sum_add_distrib])
    fun y y' => AddMonoidHom.ext fun h => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, AddSubgroup.coe_add, Pi.add_apply, cup_add_left,
        fun i => (l i).add d.tors ((hyZ y i).cup (zx h i) (e i)) ((hyZ y' i).cup (zx h i) (e i)), Finset.sum_add_distrib]
  let L : Xg →+ A := .mk' (fun h => ∑ i, inv i A (cupOneOne B (x i) h.1)) fun h k => by
    simp only [AddSubgroup.coe_add, cup_add_right,
      fun i => (l i).add d.tors ((hx i).cup (zx h i) (e i)) ((hx i).cup (zx k i) (e i)), Finset.sum_add_distrib]
  have fk : (T.comp Xg.subtype).ker.FiniteIndex := inferInstance
  have : β.flip.ker.FiniteIndex := AddSubgroup.finiteIndex_of_le (H := (T.comp Xg.subtype).ker) fun h hh =>
    AddMonoidHom.ext fun y => Finset.sum_eq_zero fun i _ => hT h.1 h.2.1 h.2.2 hh i _ (y.2 i (Set.mem_univ i))
  obtain ⟨y, hy⟩ := exists_of_ker β L fun h hh => h0 h.1 h.2.1 h.2.2 fun i w hw => by
    have h1 := hh ⟨Pi.single i w, fun j _ => by
      by_cases ej : j = i
      · subst ej; simpa using hw
      · simp [ej, zero_mem]⟩
    change ∑ j, inv j A (cupOneOne B ((Pi.single i w : ι → G → M) j) h.1) = 0 at h1
    rwa [Fintype.sum_eq_single i fun j hj => by simp [hj, inv0], Pi.single_eq_same] at h1
  refine ⟨fun i => x i - y.1 i, fun i => (hx i).sub (hyZ y i), fun i => by simpa using (W i).neg_mem (show y.1 i ∈ W i from y.2 i (Set.mem_univ i)),
    fun h hh hJ => ?_⟩
  have h1 := DFunLike.congr_fun hy ⟨h, hh, hJ⟩
  change ∑ i, inv i A (cupOneOne B (y.1 i) h) = ∑ i, inv i A (cupOneOne B (x i) h) at h1
  have h2 : ∀ i, inv i A (cupOneOne B (x i) h) = inv i A (cupOneOne B (x i - y.1 i) h) + inv i A (cupOneOne B (y.1 i) h) := fun i => by
    rw [← (l i).add d.tors (((hx i).sub (hyZ y i)).cup (hh.mono (le i)) (e i)) ((hyZ y i).cup (hh.mono (le i)) (e i)),
      ← cup_add_left, sub_add_cancel]
  simp only [h2, Finset.sum_add_distrib] at h1
  simpa using h1.symm

theorem z1_nsmul {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M] {ρ : G → M →+ M} {H : Subgroup G}
    {z : G → M} (hz : Z1 ρ H z) (n : ℕ) : Z1 ρ H (n • z) := by
  induction n with
  | zero => simpa using Z1.zero
  | succ n ih => simpa [succ_nsmul] using ih.add hz

section places
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {F : Fld} {ι κ : Type} {Q : ArtinGalois.Newton.FrobeniusTameData ι}

theorem isLevel_sumElim (hF : FiniteDimensional ℚ F) (hQ : Q.Ok p m F) (vp : κ → QPlace) (hvc : ∀ k, (vp k).char = p)
    (hvi : ∀ k k', ∀ g ∈ Gal F, g • vp k = vp k' → k = k') (hvo : ∀ w : QPlace, w.char = p → ∃ k, ∃ g ∈ Gal F, g • vp k = w)
    (q : ι → QPlace) (hq : ∀ i, (q i).ideal = Q.P i) :
    ArtinGalois.Newton.NumberFieldLevel p (Gal F) (Sum.elim vp q) := by
  have hpq : ∀ i, (p : CharactersWithLocalConditions.Zb) ∉ (q i).ideal := fun i => by rw [hq]; exact (hQ.max i).2
  have hcq : ∀ (g : GQ) i, (g • q i).char ≠ p := fun g i h => hpq i (by
    have := (g • q i).char_mem
    rw [h, QPlace.smul_ideal] at this
    have h2 := Ideal.mem_map_of_mem (MulSemiringAction.toRingHom GQ CharactersWithLocalConditions.Zb g⁻¹) this
    simp only [map_natCast] at h2
    change (p : CharactersWithLocalConditions.Zb) ∈ g⁻¹ • g • (q i).ideal at h2
    rwa [inv_smul_smul] at h2)
  have hcq' : ∀ j, (q j).char ≠ p := fun j => by simpa using hcq 1 j
  refine ⟨isOpen_gal hF, ?_, ?_⟩
  · rintro (k | i) (k' | j) g hg e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
    · exact congrArg _ (hvi k k' g hg e)
    · exact absurd (by rw [← e, QPlace.char_smul, hvc]) (hcq' j)
    · exact absurd (by rw [e, hvc]) (hcq g i)
    · have e' := congrArg QPlace.ideal e
      simp only [Sum.elim_inr, QPlace.smul_ideal, hq] at e'
      exact congrArg _ (hQ.inj i j ⟨g, hg, e'.symm⟩)
  · intro w hw
    obtain ⟨k, g, hg, e⟩ := hvo w hw
    exact ⟨.inl k, g, hg, e⟩

theorem mem_out (hQ : Q.Ok p m F) (vp : κ → QPlace) (hvc : ∀ k, (vp k).char = p) (q : ι → QPlace)
    (hq : ∀ i, (q i).ideal = Q.P i) (P : Ideal CharactersWithLocalConditions.Zb) (hP : P.IsMaximal) (hS : ¬ Q.S p F P) (x : GQ)
    (hx : x ∈ Ine P ⊓ Gal F) : x ∈ InertiaOutsidePlaces (Gal F) (Sum.elim vp q) := by
  refine ⟨hx.2, ⟨P, hP⟩, ?_, hx.1⟩
  rintro (k | i) g hg e
  · apply hS; left
    simp only [Sum.elim_inl] at e
    have := (g • vp k).char_mem
    rw [QPlace.char_smul, hvc, e] at this
    exact this
  · apply hS; right
    have e' := congrArg QPlace.ideal e
    simp only [Sum.elim_inr, QPlace.smul_ideal, hq] at e'
    exact ⟨i, g, hg, e'.symm⟩

theorem auxiliarySet_smul_iff (Q : ArtinGalois.Newton.FrobeniusTameData ι) : ∀ g ∈ Gal F, ∀ P : Ideal CharactersWithLocalConditions.Zb, Q.S p F (g • P) ↔ Q.S p F P := by
  intro g hg P
  have hp : ∀ (g : GQ) (P : Ideal CharactersWithLocalConditions.Zb), (p : CharactersWithLocalConditions.Zb) ∈ P → (p : CharactersWithLocalConditions.Zb) ∈ g • P := fun g P h =>
    by
      show (p : CharactersWithLocalConditions.Zb) ∈ Ideal.map (MulSemiringAction.toRingHom GQ CharactersWithLocalConditions.Zb g) P
      simpa using Ideal.mem_map_of_mem (MulSemiringAction.toRingHom GQ CharactersWithLocalConditions.Zb g) h
  have key : ∀ g ∈ Gal F, ∀ P : Ideal CharactersWithLocalConditions.Zb, Q.S p F P → Q.S p F (g • P) := by
    rintro g hg P (h | ⟨i, k, hk, rfl⟩)
    · exact Or.inl (hp g _ h)
    · exact Or.inr ⟨i, g * k, mul_mem hg hk, by rw [mul_smul]⟩
  refine ⟨fun h => ?_, key g hg P⟩
  have := key g⁻¹ (inv_mem hg) _ h
  rwa [inv_smul_smul] at this

theorem triv_out {X : Type} [AddCommGroup X] {a : GQ → X →+ X} (ha1 : ∀ x, a 1 x = x)
    (hac : ArtinGalois.Newton.C1S F (fun P => (p : CharactersWithLocalConditions.Zb) ∈ P) a) {ι' : Type} {v : ι' → QPlace} (hv : ArtinGalois.Newton.NumberFieldLevel p (Gal F) v) :
    Triv (ext1 (Gal F) a) (InertiaOutsidePlaces (Gal F) v) := by
  rintro j ⟨hjU, w, hw, hj⟩ x
  have hp : (p : CharactersWithLocalConditions.Zb) ∉ w.ideal := fun h => by
    obtain ⟨i, g, hg, e⟩ := hv.over_p w (QPlace.char_eq_of_mem (Fact.out) h)
    exact hw i g hg e
  exact action_trivial_on_inertia hac ha1 w.ideal w.isMaximal hp j ⟨hj, hjU⟩ x
end places


theorem inv_smul_zero {G M M' A : Type} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup M']
    [AddCommGroup A] {p : ℕ} [Fact p.Prime] {ρ : G → M →+ M} {ρ' : G → M' →+ M'} {H D : Subgroup G}
    {B : M →+ M' →+ A} {ε : G →* ℤ_[p]ˣ} {inv : InvMap G} (l : LocalDuality ε D inv) (le : D ≤ H)
    (d : IsDual ε H ρ ρ' B) (β : ℕ) {z : G → M} (hz : Z1 ρ D z) {h' : G → M'} (hh : Z1 ρ' H h')
    (hb : OneCoboundary ρ' H (β • h')) : inv A (cupOneOne B (β • z) h') = 0 := by
  have e : cupOneOne B (β • z) h' = cupOneOne B z (β • h') := by
    funext a b
    simp [cupOneOne, map_nsmul, ← nsmul_sub]
  rw [e]
  have hb' := hb.mono le
  have hh' := (z1_nsmul hh β).mono le
  exact (l.eq_zero d.tors (hz.cup hh' (d.mono le).equiv)).2 (hb'.cup_right hz hh' (d.mono le).equiv)

end ArtinGaloisProofs.TamePoitouTateOrthogonality
