import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.SubgroupBaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ValuativeReduction
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.IgusaSpecialFibre
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
section
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
namespace UnitaryShimuraModels.PointsWithModels
open AbS

structure Hy : Prop where
  rd : ReductionValuativeLifting.Hy
  rc : RedCalc
  ws : SpecialisationMapProperties
  ig : IgusaCalculus
  ir : IgusaOfEqualReduction
  lu : LiftUniq
  le : LiftEx
  la : LocAlg
variable {c : Ctx} (h : ProjectiveModelSetting c)
structure Fam : Type 1 where
  X : Type
  act : X → c.D.G → X
  act_one : ∀ x, act x 1 = x
  act_mul : ∀ x a b, act x (a * b) = act (act x a) b
  P : X → c.P
  B : X → c.B
  M : ∀ x, c.M (B x) (P x)
  z : X → (Sp c.κ ⟶ h.S.X)
  hz : ∀ x, h.Red (P x) (z x)
  rel : ∀ x x' δ, x' = act x δ ↔ Rel δ (P x) (P x')
  surj : ∀ p, ∃ x, Rel 1 (P x) p
  hN : ∀ a : c.D.G, (∀ y, a • y ∈ c.D.Λ ↔ y ∈ c.D.Λ) → c.l.InP a → (∀ y, c.l.Et y → a • y - y ∈ c.D.Λ) →
      (∀ i j, i ≠ 0 → j ≠ 0 → c.l.cw a i j = if i = j then 1 else 0) → c.l.InMirabolicUnitSubgroup a

theorem card_tor {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w) {T T' : Type} [Field T]
    [Field T'] {X : AbS T D.g} {X' : AbS T' D.g} (ι : D.O →+* End X) (ι' : D.O →+* End X') (e : X.P T ≃+ X'.P T')
    (he : ∀ b x, e (orderActionOnPoints ι b x) = orderActionOnPoints ι' b (e x)) :
    Nat.card {x : X.P T // Loc.Tor l ι 1 x} = Nat.card {x : X'.P T' // Loc.Tor l ι' 1 x} :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun x => by
    show _ ∧ _ ↔ orderActionOnPoints ι' _ (e x) = 0 ∧ _ • e x = 0
    rw [← he, ← map_nsmul, e.map_eq_zero_iff, e.map_eq_zero_iff])
theorem card_iso {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w) {T : Type} [Field T]
    {t : ℕ} {u u' : PObj D t T} {θ : Hom u.X u'.X} (hθ : PObj.IsIsoBy u u' θ) :
    Nat.card {x : u.X.P T // Loc.Tor l u.i 1 x} = Nat.card {x : u'.X.P T // Loc.Tor l u'.i 1 x} := by
  have := hθ.1
  refine card_tor l _ _ (AddEquiv.ofBijective (Hom.app θ _) ⟨fun x y e => Subtype.ext ?_, fun y => ?_⟩) fun b x => ?_
  · have := congrArg Subtype.val e
    simpa [cancel_mono] using this
  · exact ⟨⟨y.1 ≫ inv (Hom.m θ), by rw [← Hom.over θ, Category.assoc, IsIso.inv_hom_id_assoc]; exact y.2⟩,
      Subtype.ext (by simp)⟩
  · show Hom.app θ _ (Hom.app _ _ x) = Hom.app _ _ (Hom.app θ _ x)
    rw [← Hom.comp_app, ← Hom.comp_app, hθ.2.1 b]
theorem card_torsion_baseChange₂ {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w) {T T' : Type} [Field T]
    [Field T'] (σ : T ≃+* T') {i : Lev D} {u : NaiveModuliObject₂ i T} {u' : NaiveModuliObject₂ i T'} {g : u'.X.A ⟶ u.X.A}
    (hb : u.IsNaiveObjectBaseChange₂ σ.toRingHom u' g) :
    Nat.card {x : u'.X.P T' // Loc.Tor l u'.ι 1 x} = Nat.card {x : u.X.P T // Loc.Tor l u.ι 1 x} := by
  obtain ⟨e, he⟩ := bcPt_holds _ _ σ.toRingHom _ u.X u'.X g hb.1 _ (spm (algebraMap T' T'))
  have a1 : spm σ.symm.toRingHom ≫ spm σ.toRingHom = 𝟙 _ := by
    rw [← specMap_comp₂₈, ← specMap_id₁₀]; congr 1; ext; simp
  have a2 : spm σ.toRingHom ≫ spm σ.symm.toRingHom = 𝟙 _ := by
    rw [← specMap_comp₂₈, ← specMap_id₁₀]; congr 1; ext; simp
  have b1 : spm σ.symm.toRingHom ≫ spm (algebraMap T' T') ≫ spm σ.toRingHom = spm (algebraMap T T) := by
    rw [ReductionValuativeLifting.specMap_algebraMap_field_self, ReductionValuativeLifting.specMap_algebraMap_field_self, Category.id_comp, a1]
  have b2 : spm σ.toRingHom ≫ spm (algebraMap T T) = spm (algebraMap T' T') ≫ spm σ.toRingHom := by
    rw [ReductionValuativeLifting.specMap_algebraMap_field_self, ReductionValuativeLifting.specMap_algebraMap_field_self, Category.id_comp, Category.comp_id]
  refine card_tor l _ _ (e.trans (AddEquiv.ofBijective (Pt.res u.X _ b1) ⟨fun x y e => Subtype.ext ?_, fun y => ?_⟩))
    fun b x => Subtype.ext ?_
  · have := congrArg (fun z => spm σ.toRingHom ≫ z.1) e
    change spm _ ≫ spm _ ≫ x.1 = spm _ ≫ spm _ ≫ y.1 at this
    rwa [← Category.assoc, ← Category.assoc, a2, Category.id_comp, Category.id_comp] at this
  · exact ⟨Pt.res u.X _ b2 y, Subtype.ext (by
      show spm _ ≫ spm _ ≫ y.1 = y.1
      rw [← Category.assoc, a1, Category.id_comp])⟩
  · show spm σ.symm.toRingHom ≫ (e (orderActionOnPoints u'.ι b x)).1 = (spm σ.symm.toRingHom ≫ (e x).1) ≫ Hom.m (End.h (u.ι b))
    rw [he, he, Hom.app_val, Category.assoc, Category.assoc, Category.assoc, hb.2.1 b]

theorem pts_et {y : c.D.V} (hy : h.i.Pts y) : c.l.Et y := by
  rcases hy with ⟨j, rfl⟩ | ⟨r, rfl⟩
  · refine ⟨(h.i.n : ℕ), LocalAnnihilatorLattice.etaleCentral_natCast c.l h.good.1, ?_⟩
    have hn : (h.i.n : ℚ) ≠ 0 := by have := h.i.hn; positivity
    rw [SubringClass.coe_natCast, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hn,
      one_smul]
    exact c.D.e_mem j
  · exact h.good.2.2 r
theorem visible_of_etale_of_modelHypotheses (H : Hy) {y : c.D.V} (hy : c.l.Et y) : c.l.HasTrivialConjugateComponent y :=
  ((H.la _ c.D c.w c.l).1 y).2 ⟨y, 0, hy, by simp⟩
theorem two_le_residueCard₅ {k : Type} [Field k] [NumberField k] (w : FinitePlace₂ k) : 2 ≤ qw w := by
  haveI : Finite (𝓞 k ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  haveI := Ideal.Quotient.nontrivial_iff.2 w.isPrime.ne_top
  exact Finite.one_lt_card

variable {h}
namespace Fam
variable (F : Fam h) (H : Hy)
def W (x : F.X) := (F.M x).W c.l
def Std (x : F.X) : Prop := (F.M x).Std c.l
def IsSameIgusaPointInFamily (x x' : F.X) : Prop := F.Std x ∧ F.Std x' ∧ (F.M x).IsSameIgusaPoint c.l (F.M x')
theorem rel' (x δ) : Rel δ (F.P x) (F.P (F.act x δ)) := (F.rel _ _ _).1 rfl
include H
theorem W_act (x δ) : F.W (F.act x δ) = (F.W x).comap (c.l.cw δ).mulVecLin :=
  (H.ig c).1 _ _ _ _ _ _ δ (F.rel' x δ)
theorem std_act {x δ} (hx : F.Std x) (hδ : c.l.InP δ) : F.Std (F.act x δ) := by
  have := F.W_act H x δ
  rw [show F.W x = _ from hx, comap_std hδ] at this
  exact this
theorem W_ne (x) : F.W x ≠ ⊥ := (H.ws c _ _ (F.M x)).2.2.2.2.1
theorem W_le (x) : Module.finrank (Kw c.w) (F.W x) ≤ c.D.N := by
  simpa using Submodule.finrank_le (F.W x)
theorem W_red {x x'} (e : F.z x = F.z x') : Module.finrank (Kw c.w) (F.W x) = Module.finrank (Kw c.w) (F.W x') := by
  obtain ⟨θ, hθ, -⟩ := ((H.rc c h).2.2.2.2.2.1 _ _ _ _ (F.M x) (F.M x') _ _ (F.hz x) (F.hz x')).1 e
  have := card_iso c.l hθ
  rw [(H.ws c _ _ (F.M x)).2.2.2.2.2, (H.ws c _ _ (F.M x')).2.2.2.2.2] at this
  have h1 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_neZero _) (Nat.pow_right_injective (two_le_residueCard₅ c.w) this)
  have h2 := F.W_le H x
  have h3 := F.W_le H x'
  unfold W at *
  omega
theorem frob {x δ} {a : ℕ} (hδ : c.l.FrT δ a)
    (hW : ∀ y, IntV y → ∃ y', IntV y' ∧ c.l.cw δ *ᵥ y - y' ∈ F.W x) :
    ∃ σ : c.κ →+* c.κ, (∀ y, σ y = y ^ qw c.w ^ a) ∧ F.z (F.act x δ) = spm σ ≫ F.z x := by
  obtain ⟨f, hf⟩ := IgusaPoints.residueCard_eq_prime_pow₂ c.l
  haveI := Fact.mk c.l.prime
  haveI : CharP c.κ c.l.p := (CharP.charP_iff_prime_eq_zero c.l.prime).2 (IgusaPoints.p_zero c)
  have hσ : ∀ y, iterateFrobenius c.κ c.l.p (f * a) y = y ^ qw c.w ^ a := fun y => by
    rw [iterateFrobenius_def, hf, ← pow_mul c.l.p]
  refine ⟨_, hσ, ((H.rc c h).2.2.2.2.1 _ _ _ _ (F.M x) (F.M _) _ _ _ (F.hz x) (F.hz _) ?_).2 ?_⟩
  · ext y
    obtain ⟨b, hb⟩ := h.res y
    have e1 : residue _ (h.r y) = residue _ (c.s b) := by
      rw [← h.hs, ← sub_eq_zero, ← map_sub, RingHom.comp_apply, ← map_sub, residue_eq_zero_iff]
      exact map_nonunit h.r _ hb
    have e2 : residue _ (c.s b) ^ qw c.w = residue _ (c.s b) := by
      rw [← sub_eq_zero, ← map_pow, ← map_pow, ← map_sub, ← map_sub, residue_eq_zero_iff]
      apply c.ov
      haveI := c.w.isMaximal
      haveI : Finite (𝓞 c.k ⧸ c.w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ c.w.ne_bot
      letI : Field (𝓞 c.k ⧸ c.w.asIdeal) := Ideal.Quotient.field _
      letI := Fintype.ofFinite (𝓞 c.k ⧸ c.w.asIdeal)
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, qw, Nat.card_eq_fintype_card, FiniteField.pow_card,
        sub_self]
    show iterateFrobenius c.κ c.l.p (f * a) (residue _ (h.r y)) = residue _ (h.r y)
    rw [hσ, e1]
    clear hσ hδ
    induction a with
    | zero => simp
    | succ a ih => rw [pow_succ, pow_mul, ih, e2]
  · obtain ⟨g, h1, h2⟩ := (H.ig c).2.1 _ _ _ _ (F.M x) (F.M _) δ a _ (F.rel' x δ) hδ hσ hW
    exact ⟨g, h1, fun y hy => h2 y (pts_et h hy)⟩
theorem isSameIgusaPoint_act_of_inN {x δ} (hx : F.Std x) (hδ : c.l.InMirabolicUnitSubgroup δ) : F.IsSameIgusaPointInFamily x (F.act x δ) :=
  ⟨hx, F.std_act H hx hδ.1, (H.ig c).2.2.1 _ _ _ _ _ _ δ (F.rel' x δ) hx hδ⟩
omit H in
theorem isSameIgusaPoint_symm {x x'} (a : F.IsSameIgusaPointInFamily x x') : F.IsSameIgusaPointInFamily x' x := by
  obtain ⟨h1, h2, θ, h3, h4⟩ := a
  obtain ⟨b, hb, e, -⟩ := ReductionValuativeLifting.isoBy_inv h3
  refine ⟨h2, h1, b, hb, fun y hy => Subtype.ext ?_⟩
  rw [← h4 y hy, Hom.app_val, Hom.app_val, Category.assoc, e, Category.comp_id]
omit H in
theorem isSameIgusaPoint_trans {x x' x''} (a : F.IsSameIgusaPointInFamily x x') (b : F.IsSameIgusaPointInFamily x' x'') : F.IsSameIgusaPointInFamily x x'' := by
  obtain ⟨h1, -, θ, h3, h4⟩ := a
  obtain ⟨-, h2, θ', h5, h6⟩ := b
  exact ⟨h1, h2, _, ReductionValuativeLifting.isoBy_comp h3 h5, fun y hy => by rw [Hom.comp_app, h4 y hy, h6 y hy]⟩
theorem isSameIgusaPoint_act {x x' δ} (a : F.IsSameIgusaPointInFamily x x') (hδ : c.l.InP δ) : F.IsSameIgusaPointInFamily (F.act x δ) (F.act x' δ) :=
  ⟨F.std_act H a.1 hδ, F.std_act H a.2.1 hδ,
    (H.ig c).2.2.2 _ _ _ _ _ _ _ _ _ _ _ _ δ (F.rel' x δ) (F.rel' x' δ) a.1 a.2.1 hδ a.2.2⟩
theorem z_K (x) {a} (ha : a ∈ h.i.K) : F.z (F.act x a) = F.z x := by
  obtain ⟨u, y, l, h1, h2, h3⟩ := F.hz x
  obtain ⟨u', l'⟩ := H.rd.ent _ _ _ _ h.i (F.P (F.act x a))
  have := ((H.rd.lv _ _ _ _ h.i ReductionValuativeLifting.isUnit_subtype_comp_discriminant).2.2 _ _ u u' l l').2 ⟨a, ha, F.rel' x a⟩
  rw [(h.S.pt_iff _ u u').2 this] at h2
  exact ((H.rc c h).1 _).unique (F.hz _) ⟨u', y, l', h1, h2, h3⟩
theorem reduction_eq_iff_isSameIgusaPoint {x x'} (hx : F.Std x) (hx' : F.Std x') :
    F.z x = F.z x' ↔ ∃ a ∈ h.i.K, c.l.InP a ∧ F.IsSameIgusaPointInFamily (F.act x a) x' := by
  constructor
  · intro e
    obtain ⟨θ, hθ⟩ := ((H.rc c h).2.2.2.2.2.1 _ _ _ _ (F.M x) (F.M x') _ _ (F.hz x) (F.hz x')).1 e
    obtain ⟨a, h1, h2, h3⟩ := (H.ir c h.i h.good).1 _ _ _ _ _ _ θ hx hx' hθ
    exact ⟨a, h1, h2, F.std_act H hx h2, hx', h3 _ _ _ (F.rel' x a)⟩
  · rintro ⟨a, h1, -, -, -, θ, h3, h4⟩
    rw [← F.z_K H x h1]
    exact ((H.rc c h).2.2.2.2.2.1 _ _ _ _ (F.M _) (F.M x') _ _ (F.hz _) (F.hz x')).2
      ⟨θ, h3, fun y hy => h4 y (visible_of_etale_of_modelHypotheses H (pts_et h hy))⟩
theorem inN_of_isSameIgusaPoint_act {x a} (ha : a ∈ h.i.K) (e : F.IsSameIgusaPointInFamily x (F.act x a)) : c.l.InMirabolicUnitSubgroup a := by
  obtain ⟨h1, h2, h3⟩ := (H.ir c h.i h.good).2 _ _ _ _ _ _ a ha (F.rel' x a) e.1 e.2.1 e.2.2
  exact F.hN a ha.1 h1 h2 h3
theorem split_of {x γ} (hγ : c.l.Slope γ) (e : F.act x γ = x) : ∃ ν, c.l.InMirabolicUnitSubgroup ν ∧ c.Split (F.P (F.act x ν)) := by
  obtain ⟨ν, h1, h2, h3⟩ := diag_conj H.la hγ
  refine ⟨ν, h1, _, (F.rel _ _ _).1 ?_, h2, h3⟩
  rw [← F.act_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, F.act_mul, e]
theorem uniq {x x' γ γ'} (hγ : c.l.Slope γ) (hγ' : c.l.Slope γ') (e : F.act x γ = x) (e' : F.act x' γ' = x')
    (a : F.IsSameIgusaPointInFamily x x') : ∃ m, c.l.InMirabolicUnitSubgroup m ∧ x' = F.act x m := by
  obtain ⟨ν, h1, h2⟩ := F.split_of H hγ e
  obtain ⟨ν', h1', h2'⟩ := F.split_of H hγ' e'
  have b := F.isSameIgusaPoint_trans (F.isSameIgusaPoint_symm (F.isSameIgusaPoint_act_of_inN H a.1 h1)) (F.isSameIgusaPoint_trans a (F.isSameIgusaPoint_act_of_inN H a.2.1 h1'))
  obtain ⟨m, r, m1, m2, m3, m4⟩ := H.lu c _ _ _ _ _ _ h2 h2' b.1 b.2.1 b.2.2
  refine ⟨ν * m * ν'⁻¹, inN_mul H.la (inN_mul H.la h1 (F.hN m m1 m2 m3 m4)) (inN_inv H.la h1'), ?_⟩
  rw [F.act_mul, F.act_mul, ← (F.rel _ _ _).2 r, ← F.act_mul, mul_inv_cancel, F.act_one]
theorem lift (h1 : Finite (ResidueField h.R)) (h2 : Smooth h.S.f)
    (h3 : ∀ (K : Type) [Field K] [Algebra h.R K] [IsFractionRing h.R K] (j : Lev c.D)
      (T : Sh j ((algebraMap h.R K).comp h.s₀)), IsProper T.f) {x δ} (hδ : c.l.InP δ) (a : F.IsSameIgusaPointInFamily x (F.act x δ)) :
    ∃ x' n, F.IsSameIgusaPointInFamily x x' ∧ c.l.InMirabolicUnitSubgroup n ∧ F.act x' (δ * n) = x' := by
  obtain ⟨p, B', M', ⟨γ, r, -, hγ⟩, s, i⟩ := H.le c h _ _ (F.M x) h1 h2 h3 a.1
  obtain ⟨x₁, r₁⟩ := F.surj p
  obtain ⟨c1, c2, c3, -⟩ := H.rd.rc _ c.D _ (c.𝒪.subtype.comp c.s)
  have r₂ : Rel 1 p (F.P x₁) := by simpa using c3 _ _ _ r₁
  have s₁ : F.Std x₁ := by
    have := (H.ig c).1 _ _ _ _ M' (F.M x₁) 1 r₂
    rw [show M'.W c.l = _ from s, comap_std inParabolic_one₂] at this
    exact this
  have i₁ : F.IsSameIgusaPointInFamily x x₁ := ⟨a.1, s₁, (H.ig c).2.2.2 _ _ _ _ _ _ _ _ _ M' _ _ 1 (c1 _) r₂ a.1 s inParabolic_one₂ i⟩
  have e : F.act x₁ γ = x₁ := ((F.rel _ _ _).2 (by simpa using c2 _ _ _ _ _ (c2 _ _ _ _ _ r₁ r) r₂)).symm
  have en : ∀ n : ℕ, F.act x₁ (γ ^ n) = x₁ := fun n => by
    induction n with
    | zero => rw [pow_zero, F.act_one]
    | succ n ih => rw [pow_succ, F.act_mul, ih, e]
  obtain ⟨n, hn⟩ := slope_conj hγ hδ
  have e' : F.act (F.act x₁ δ) (δ⁻¹ * γ ^ n * δ) = F.act x₁ δ := by
    rw [← F.act_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, F.act_mul, en]
  obtain ⟨m, m1, m2⟩ := F.uniq H hn hγ e' e
    (F.isSameIgusaPoint_trans (F.isSameIgusaPoint_symm (F.isSameIgusaPoint_act H i₁ hδ)) (F.isSameIgusaPoint_trans (F.isSameIgusaPoint_symm a) i₁))
  exact ⟨x₁, m, i₁, m1, by rw [F.act_mul, ← m2]⟩
theorem z_surj (z : Sp c.κ ⟶ h.S.X) (hz : z ≫ h.S.f = spm ((residue _).comp h.r)) : ∃ x, F.z x = z := by
  obtain ⟨p, u, y, l, h1, h2, h3⟩ := (H.rc c h).2.1 z hz
  obtain ⟨x, r⟩ := F.surj p
  obtain ⟨u', l'⟩ := H.rd.ent _ _ _ _ h.i (F.P x)
  have := ((H.rd.lv _ _ _ _ h.i ReductionValuativeLifting.isUnit_subtype_comp_discriminant).2.2 _ _ u' u l' l).2 ⟨1, one_mem _, r⟩
  rw [← (h.S.pt_iff _ u' u).2 this] at h2
  exact ⟨x, ((H.rc c h).1 _).unique (F.hz _) ⟨u', y, l', h1, h2, h3⟩⟩
theorem aff (x) {T : Type} [Field T] (σ : c.κ ≃+* T)
    (hh : ∀ o : NaiveModuliObject₂ h.i T, (spm σ.toRingHom ≫ F.z x) ≫ h.S.c = h.S.pt (σ.toRingHom.comp ((residue _).comp h.r)) o →
      Nat.card {x : o.X.P T // Loc.Tor c.l o.ι 1 x} ≠ qw c.w ^ (c.D.N * (c.D.N - 1))) :
    2 ≤ Module.finrank (Kw c.w) (F.W x) := by
  obtain ⟨o, hk, θ, h1, h2, -⟩ := ReductionValuativeLifting.red_obj H.rd (F.M x) (F.hz x)
  obtain ⟨o', g, hb⟩ := (H.rd.ob _ c.D _ _ σ.toRingHom).1 h.i o
  have := hh o' (by rw [h.S.pt_bc _ _ o o' g hb, Category.assoc, h1])
  have e := card_iso c.l h2
  rw [(H.ws c _ _ (F.M x)).2.2.2.2.2] at e
  rw [card_torsion_baseChange₂ c.l σ hb] at this
  have h0 : Module.finrank (Kw c.w) (F.W x) ≠ 0 := fun e0 => F.W_ne H x (Submodule.finrank_eq_zero.1 e0)
  have h1 : Module.finrank (Kw c.w) (F.W x) ≠ 1 := fun e1 => this (by
    rw [show Module.finrank (Kw c.w) ((F.M x).W c.l) = 1 from e1] at e; exact e.symm)
  omega
end Fam
end UnitaryShimuraModels.PointsWithModels
end
end
section
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
namespace UnitaryShimuraModels.IntegralMatrixSlopeBounds
open UnitaryShimuraModels.PointsWithModels
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w) [NeZero D.N]

theorem isIntegralMatrix_one₃ : IsIntegralMatrix₅ (1 : Matrix (Fin D.N) (Fin D.N) (Kw w)) := fun i j => by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem isIntegralMatrix_mul_of_square {A B : Matrix (Fin D.N) (Fin D.N) (Kw w)} (hA : IsIntegralMatrix₅ A) (hB : IsIntegralMatrix₅ B) : IsIntegralMatrix₅ (A * B) :=
  fun i j => by
    rw [Matrix.mul_apply]
    refine Valuation.map_sum_le _ fun t _ => ?_
    rw [map_mul]
    exact mul_le_one' (hA i t) (hB t j)

theorem isIntegralMatrix_localComponent {a : D.G} (ha : ∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ) : IsIntegralMatrix₅ (l.cw a) := by
  have := (l.ι_mem (l.cw a * 1)).1 (by
    rw [← l.smul_embedding_eq_localMatrix_mul]; exact (ha _).2 ((l.ι_mem 1).2 isIntegralMatrix_one₃))
  simpa using this

theorem col_int {P S : Matrix (Fin D.N) (Fin D.N) (Kw w)} {ρ : WithZero (Multiplicative ℤ)} (hP : IsIntegralMatrix₅ P)
    (hS : ∀ i, Valued.v (S i 0) ≤ ρ) (i : Fin D.N) : Valued.v ((P * S) i 0) ≤ ρ := by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun t _ => ?_
  rw [map_mul]
  calc _ ≤ 1 * ρ := mul_le_mul' (hP i t) (hS t)
    _ = ρ := one_mul _

theorem col_mul {S Q : Matrix (Fin D.N) (Fin D.N) (Kw w)} {ρ : WithZero (Multiplicative ℤ)}
    (hS : ∀ i, Valued.v (S i 0) ≤ ρ) (hQ : ∀ t, t ≠ 0 → Q t 0 = 0) (hQ0 : Valued.v (Q 0 0) ≤ 1) (i : Fin D.N) :
    Valued.v ((S * Q) i 0) ≤ ρ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 0 (fun t _ ht => by rw [hQ t ht, mul_zero]) (by simp), map_mul]
  calc _ ≤ ρ * 1 := mul_le_mul' (hS i) hQ0
    _ = ρ := mul_one _

theorem row_int {T S : Matrix (Fin D.N) (Fin D.N) (Kw w)} (hT : ∀ i j, i ≠ 0 → Valued.v (T i j) ≤ 1) (hS : IsIntegralMatrix₅ S)
    (i j : Fin D.N) (hi : i ≠ 0) : Valued.v ((T * S) i j) ≤ 1 := by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun t _ => ?_
  rw [map_mul]
  exact mul_le_one' (hT i t hi) (hS t j)

theorem row_mul {P Y : Matrix (Fin D.N) (Fin D.N) (Kw w)} (hP : IsIntegralMatrix₅ P) (hP0 : ∀ i, i ≠ 0 → P i 0 = 0)
    (hY : ∀ i j, i ≠ 0 → Valued.v (Y i j) ≤ 1) (i j : Fin D.N) (hi : i ≠ 0) : Valued.v ((P * Y) i j) ≤ 1 := by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun t _ => ?_
  by_cases ht : t = 0
  · simp [ht, hP0 i hi]
  · rw [map_mul]
    exact mul_le_one' (hP i t) (hY t j ht)

theorem slope_core {a₁ g a d : D.G} (h1 : IsIntegralMatrix₅ (l.cw a₁)) (h1' : IsIntegralMatrix₅ (l.cw a₁⁻¹)) (hp : l.InP a₁)
    (hg : IsIntegralMatrix₅ (l.cw g)) (hg' : IsIntegralMatrix₅ (l.cw g⁻¹)) (ha : IsIntegralMatrix₅ (l.cw a)) (ha' : IsIntegralMatrix₅ (l.cw a⁻¹))
    (hT : ∀ i j, i ≠ 0 → Valued.v (l.cw (g⁻¹ * d) i j) ≤ 1)
    (hS : ∀ i, Valued.v (l.cw (d⁻¹ * g) i 0) ≤ WithZero.exp (-1 : ℤ))
    (hΓ : l.InP (a₁ * (g⁻¹ * (d * a) * g) * a₁⁻¹)) : l.Slope (a₁ * (g⁻¹ * (d * a) * g) * a₁⁻¹) := by
  refine ⟨hΓ, fun i j hi _ => ?_⟩
  have e1 : a₁ * (g⁻¹ * (d * a) * g) * a₁⁻¹ = a₁ * ((g⁻¹ * d) * (a * g * a₁⁻¹)) := by group
  have b1 : Valued.v (l.cw (a₁ * (g⁻¹ * (d * a) * g) * a₁⁻¹) i j) ≤ 1 := by
    have i3 : IsIntegralMatrix₅ (l.cw (a * g * a₁⁻¹)) := by
      rw [map_mul, map_mul]; exact isIntegralMatrix_mul_of_square (isIntegralMatrix_mul_of_square ha hg) h1'
    rw [e1, map_mul l.cw a₁, map_mul l.cw (g⁻¹ * d)]
    exact row_mul h1 hp (row_int hT i3) i j hi
  have e2 : (a₁ * (g⁻¹ * (d * a) * g) * a₁⁻¹)⁻¹ = a₁ * g⁻¹ * a⁻¹ * ((d⁻¹ * g) * a₁⁻¹) := by group
  have b2 : Valued.v (l.cw (a₁ * (g⁻¹ * (d * a) * g) * a₁⁻¹)⁻¹ 0 0) ≤ WithZero.exp (-1 : ℤ) := by
    rw [e2, map_mul, map_mul l.cw (d⁻¹ * g), map_mul, map_mul]
    exact col_int (isIntegralMatrix_mul_of_square (isIntegralMatrix_mul_of_square h1 hg') ha') (col_mul hS (fun t ht => inParabolic_inv hp t ht) (h1' 0 0)) 0
  have e3 := inv_00 hΓ
  have e4 := congrArg Valued.v e3
  rw [map_mul, map_one] at e4
  refine b1.trans_lt (lt_of_not_ge fun hle => ?_)
  have : (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-1 : ℤ) := by
    calc (1 : WithZero (Multiplicative ℤ)) = _ := e4.symm
      _ ≤ WithZero.exp (-1 : ℤ) * 1 := mul_le_mul' b2 hle
      _ = _ := mul_one _
  rw [← WithZero.exp_zero, WithZero.exp_le_exp] at this
  omega

theorem line {ϖ : Kw w} (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ)) (W : Submodule (Kw w) (Fin D.N → Kw w)) (r : ℕ)
    {a z : Fin D.N → Kw w} (ha : a ∈ W) (hz : IntV z) (e : Pi.single 0 (ϖ ^ (r + 1))⁻¹ = a + z) :
    ∃ x : Fin D.N → Kw w, IntV x ∧ x 0 = 0 ∧ (Pi.single 0 1 + ϖ ^ (r + 1) • x) ∈ W := by
  classical
  have h0 : ϖ ≠ 0 := fun h => by
    rw [h, map_zero] at hϖ; exact WithZero.exp_ne_zero hϖ.symm
  have hn : ϖ ^ (r + 1) ≠ 0 := pow_ne_zero _ h0
  have vlt : Valued.v (ϖ ^ (r + 1)) < 1 := by
    rw [map_pow, hϖ, ← WithZero.exp_nsmul, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    simp; omega
  set u : Kw w := 1 - ϖ ^ (r + 1) * z 0 with hu
  have vs : Valued.v (ϖ ^ (r + 1) * z 0) < 1 := by
    rw [map_mul]
    calc _ ≤ Valued.v (ϖ ^ (r + 1)) * 1 := mul_le_mul' le_rfl (hz 0)
      _ < 1 := by simpa using vlt
  have vu : Valued.v u = 1 := Valuation.map_one_sub_of_lt _ vs
  have hu0 : u ≠ 0 := fun h => by simp [h] at vu
  have ai : ∀ i, a i = (Pi.single 0 (ϖ ^ (r + 1))⁻¹ : Fin D.N → Kw w) i - z i := fun i => by
    rw [e]; simp
  refine ⟨Function.update (fun i => -(u⁻¹ * z i)) 0 0, fun i => ?_, by simp, ?_⟩
  · by_cases hi : i = 0
    · simp [hi]
    · rw [Function.update_of_ne hi, Valuation.map_neg, map_mul, map_inv₀, vu, inv_one, one_mul]
      exact hz i
  · have : (Pi.single 0 1 + ϖ ^ (r + 1) • Function.update (fun i => -(u⁻¹ * z i)) 0 0 : Fin D.N → Kw w) =
        (u⁻¹ * ϖ ^ (r + 1)) • a := by
      funext i
      by_cases hi : i = 0
      · subst hi
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_self, Pi.single_eq_same, ai]
        field_simp
        simp [hu]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_of_ne hi, ai, Pi.single_eq_of_ne hi]
        ring
    rw [this]
    exact W.smul_mem _ ha
end UnitaryShimuraModels.IntegralMatrixSlopeBounds
end
end
section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
namespace UnitaryShimuraModels.IntegralMatrixSlopeBounds
open UnitaryShimuraModels.PointsWithModels AbS IntegralClosureCorrespondence
variable {c : Ctx} (h : ProjectiveModelSetting c)

theorem uni_val : Valued.v (uni c) = WithZero.exp (-1 : ℤ) := c.l.b₀_val
theorem uni_ne : uni c ≠ 0 := fun e => by
  have := uni_val (c := c)
  rw [e, map_zero] at this; exact WithZero.exp_ne_zero this.symm
theorem uni_pow (n : ℕ) : Valued.v (uni c ^ n) = WithZero.exp (-(n : ℤ)) := by
  rw [map_pow, uni_val, ← WithZero.exp_nsmul]; simp

def ScaledFirstColumnMatrix (c : Ctx) (r : ℕ) (x : Fin c.D.N → Kw c.w) : Matrix (Fin c.D.N) (Fin c.D.N) (Kw c.w) :=
  Matrix.of fun i j => if j = 0 then uni c ^ (r + 1) * x i else 0

variable {r : ℕ} {x : Fin c.D.N → Kw c.w}
theorem Em_sq (hx : x 0 = 0) : ScaledFirstColumnMatrix c r x * ScaledFirstColumnMatrix c r x = 0 := by
  ext i j; simp [ScaledFirstColumnMatrix, Matrix.mul_apply, hx]
theorem Em_int (hi : IntV x) : IsIntegralMatrix₅ (ScaledFirstColumnMatrix c r x) := fun i j => by
  simp only [ScaledFirstColumnMatrix, Matrix.of_apply]
  split_ifs
  · rw [map_mul, uni_pow]
    refine mul_le_one' ?_ (hi i)
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  · simp

theorem ex_g (la : LocAlg) (r : ℕ) (hx : x 0 = 0) (hi : IntV x) :
    ∃ g ∈ h.i.K, c.l.cw g = 1 + ScaledFirstColumnMatrix c r x ∧ c.l.cw g⁻¹ = 1 - ScaledFirstColumnMatrix c r x := by
  have E2 := Em_sq (c := c) (r := r) hx
  obtain ⟨g, h1, h2, h3⟩ := c.l.sec ⟨1 + ScaledFirstColumnMatrix c r x, 1 - ScaledFirstColumnMatrix c r x, by simp [mul_sub, add_mul, E2],
    by simp [sub_mul, mul_add, E2]⟩ 0
  have h1 : c.l.cw g = 1 + ScaledFirstColumnMatrix c r x := h1
  have hinv : c.l.cw g⁻¹ = 1 - ScaledFirstColumnMatrix c r x := by
    have e : c.l.cw g⁻¹ * c.l.cw g = 1 := by rw [← map_mul]; simp
    calc c.l.cw g⁻¹ = c.l.cw g⁻¹ * (c.l.cw g * (1 - ScaledFirstColumnMatrix c r x)) := by
          rw [h1]; simp [mul_sub, add_mul, E2]
      _ = _ := by rw [← mul_assoc, e, one_mul]
  have sim : c.D.Sim g 1 := by simpa using h2
  have i1 : IsIntegralMatrix₅ (c.l.cw g) := fun i j => by
    rw [h1]; exact Valuation.map_add_le _ (isIntegralMatrix_one₃ i j) (Em_int hi i j)
  have i2 : IsIntegralMatrix₅ (c.l.cw g⁻¹) := fun i j => by
    rw [hinv]; exact Valuation.map_sub_le _ (isIntegralMatrix_one₃ i j) (Em_int hi i j)
  have hL := (la _ c.D c.w c.l).2.2.2.2.1 g sim h3 i1 i2
  have h8 := (la _ c.D c.w c.l).2.2.2.2.2.2.2.1 g 1 h3 (fun y hy => by simpa using (hL y).2 hy)
  refine ⟨g, ⟨hL, fun j => ?_, fun s => ?_⟩, h1, hinv⟩
  · simpa using h8 _ (pts_et h (Or.inl ⟨j, rfl⟩))
  · simpa using h8 _ (pts_et h (Or.inr ⟨s, rfl⟩))

theorem rows_T (hr : 0 < r) (hi : IntV x) (i j : Fin c.D.N) (h0 : i ≠ 0) :
    Valued.v (((1 - ScaledFirstColumnMatrix c r x) * dg c r) i j) ≤ 1 := by
  rw [dg, Matrix.mul_diagonal]
  by_cases hj : j = 0
  · subst hj
    have e : (1 - ScaledFirstColumnMatrix c r x) i 0 * Function.update (fun _ => (1 : Kw c.w)) 0 ((uni c) ^ r)⁻¹ 0 = -(uni c * x i) := by
      have := pow_ne_zero r (uni_ne (c := c))
      simp only [Matrix.sub_apply, Matrix.one_apply_ne h0, ScaledFirstColumnMatrix, Matrix.of_apply, if_true, Function.update_self]
      field_simp
      ring
    refine (le_of_eq (congrArg Valued.v e)).trans ?_
    rw [Valuation.map_neg, map_mul, uni_val]
    refine mul_le_one' ?_ (hi i)
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  · simp only [Function.update_of_ne hj, mul_one, Matrix.sub_apply, ScaledFirstColumnMatrix, Matrix.of_apply, if_neg hj, sub_zero]
    exact isIntegralMatrix_one₃ i j

def diagUniformizerPow (c : Ctx) (r : ℕ) : Matrix (Fin c.D.N) (Fin c.D.N) (Kw c.w) :=
  Matrix.diagonal (Function.update (fun _ => 1) 0 ((uni c) ^ r))
theorem dg_mul_diagUniformizerPow (r : ℕ) : dg c r * diagUniformizerPow c r = 1 := by
  rw [dg, diagUniformizerPow, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  by_cases hi : i = 0
  · subst hi; simp [pow_ne_zero r (uni_ne (c := c))]
  · simp [Function.update_of_ne hi]

theorem cols_S (hr : 0 < r) (hx : x 0 = 0) (hi : IntV x) (i : Fin c.D.N) :
    Valued.v ((diagUniformizerPow c r * (1 + ScaledFirstColumnMatrix c r x)) i 0) ≤ WithZero.exp (-1 : ℤ) := by
  rw [diagUniformizerPow, Matrix.diagonal_mul]
  by_cases h0 : i = 0
  · subst h0
    simp only [Function.update_self, Matrix.add_apply, Matrix.one_apply_eq, ScaledFirstColumnMatrix, Matrix.of_apply, if_true, hx, mul_zero,
      add_zero, mul_one]
    rw [uni_pow, WithZero.exp_le_exp]; omega
  · simp only [Function.update_of_ne h0, one_mul, Matrix.add_apply, Matrix.one_apply_ne h0, ScaledFirstColumnMatrix, Matrix.of_apply,
      if_true, zero_add]
    rw [map_mul, uni_pow]
    calc _ ≤ WithZero.exp (-((r + 1 : ℕ) : ℤ)) * 1 := mul_le_mul' le_rfl (hi i)
      _ ≤ _ := by rw [mul_one, WithZero.exp_le_exp]; push_cast; omega

theorem line_comap {G G' : Matrix (Fin c.D.N) (Fin c.D.N) (Kw c.w)} (e : G' * G = 1) {f b : Fin c.D.N → Kw c.w}
    (hf : G *ᵥ b = f) : (Submodule.span (Kw c.w) {f}).comap G.mulVecLin = Submodule.span (Kw c.w) {b} := by
  ext y
  simp only [Submodule.mem_comap, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have := congrArg (G' *ᵥ ·) ht
    simpa [← hf, Matrix.mulVec_smul, Matrix.mulVec_mulVec, e] using this
  · rintro ⟨t, rfl⟩
    exact ⟨t, by rw [Matrix.mulVec_smul, hf]⟩

theorem g_e0 (hx : x 0 = 0) :
    (1 + ScaledFirstColumnMatrix c r x) *ᵥ Pi.single 0 1 = Pi.single 0 1 + uni c ^ (r + 1) • x := by
  funext i
  simp [Matrix.mulVec_single, ScaledFirstColumnMatrix, Matrix.one_apply, Pi.single_apply]

theorem inParabolic_of_mulVec_mem_span {γ : c.D.G} (hγ : c.l.cw γ *ᵥ Pi.single 0 1 ∈ Submodule.span (Kw c.w) {(Pi.single 0 1 : Fin c.D.N → Kw c.w)}) :
    c.l.InP γ := fun i hi => by
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hγ
  have := congrFun ht i
  simp [Matrix.mulVec_single, Pi.single_eq_of_ne hi] at this
  exact this.symm

theorem fin_eq (ws : SpecialisationMapProperties) {B B' : c.B} {p p' : c.P} (M : c.M B p) (M' : c.M B' p') {θ : Hom M.v.X M'.v.X}
    (hθ : PObj.IsIsoBy M.v M'.v θ) :
    Module.finrank (Kw c.w) (M.W c.l) = Module.finrank (Kw c.w) (M'.W c.l) := by
  have := card_iso c.l hθ
  rw [(ws c _ _ M).2.2.2.2.2, (ws c _ _ M').2.2.2.2.2] at this
  have h1 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_neZero _) (Nat.pow_right_injective (two_le_residueCard₅ c.w) this)
  have h2 : Module.finrank (Kw c.w) (M.W c.l) ≤ c.D.N := by simpa using Submodule.finrank_le (M.W c.l)
  have h3 : Module.finrank (Kw c.w) (M'.W c.l) ≤ c.D.N := by simpa using Submodule.finrank_le (M'.W c.l)
  omega
end UnitaryShimuraModels.IntegralMatrixSlopeBounds
end
end
section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
namespace UnitaryShimuraModels
open UnitaryShimuraModels.PointsWithModels AbS IntegralClosureCorrespondence IntegralMatrixSlopeBounds

theorem splitLiftOfFixedPoint_of_redCalc (ws : SpecialisationMapProperties) (ig : IgusaCalculus) (ir : IgusaOfEqualReduction) (rc : RedCalc) (la : LocAlg) (rl : RelCalc) (ac : Act)
    (en : Entry) (lc : LevelStructureCalculus) : SplitLiftOfFixedPoint := by
  intro c h B B' p p' M M' z r d a hr hM hd hp hp' ha hrel hsp
  classical
  obtain ⟨-, c2, c3, -⟩ := rl _ c.D _ (c.𝒪.subtype.comp c.s)
  have act : ∀ (q : c.P) δ, ∃ q', Rel δ q q' := fun q δ => ac _ c.D _ _ q δ ReductionValuativeLifting.isUnit_subtype_comp_discriminant
  have mdl : ∀ q : c.P, ∃ B'' : c.B, Nonempty (c.M B'' q) := fun q => by
    obtain ⟨B₁, y, -, hy⟩ := (rc c h).2.2.1 q
    exact ⟨B₁, ((rc c h).2.2.2.1 _ _ _ hy).1⟩
  have std_of : ∀ {B₁ B₂ : c.B} {q q' : c.P} (N : c.M B₁ q) (N' : c.M B₂ q') {δ : c.D.G}, Rel δ q q' → c.l.InP δ →
      N.Std c.l → N'.Std c.l := by
    intro B₁ B₂ q q' N N' δ r' hδ hN
    have := (ig c).1 _ _ _ _ N N' δ r'
    rw [show N.W c.l = _ from hN, comap_std hδ] at this
    exact this
  have obj63 : (Pi.single 0 1 : Fin c.D.N → Kw c.w) ≠ 0 := fun e => by
    simpa using congrFun e 0
  obtain ⟨θ, hθ, -⟩ := ((rc c h).2.2.2.2.2.1 _ _ _ _ M M' _ _ hp hp').1 rfl
  have fr1 : Module.finrank (Kw c.w) (M'.W c.l) = 1 := by
    rw [← fin_eq ws M M' hθ, show M.W c.l = _ from hM]
    exact finrank_span_singleton obj63
  have et0 : c.l.Et 0 := ⟨(1 : ℕ), LocalAnnihilatorLattice.etaleCentral_natCast c.l fun e => c.l.prime.one_lt.ne' (Nat.dvd_one.1 e), by simp⟩
  obtain ⟨-, hj⟩ := ((ws c _ _ M').2.2.2.1 0 (Matrix.of fun i j => if j = 0 then
    (Pi.single 0 ((uni c) ^ (r + 1))⁻¹ : Fin c.D.N → Kw c.w) i else 0) et0).1 (by rw [zero_add]; exact hsp)
  obtain ⟨a0, ha0, z0, hz0, e0⟩ := hj 0
  obtain ⟨x, hx, hx0, hf⟩ := line uni_val (M'.W c.l) r ha0 hz0 (by
    rw [← e0]; funext i; simp)
  set f : Fin c.D.N → Kw c.w := Pi.single 0 1 + uni c ^ (r + 1) • x with hfd
  have fne : f ≠ 0 := fun e => by
    have := congrFun e 0
    simp [hfd, hx0] at this
  have hW' : M'.W c.l = Submodule.span (Kw c.w) {f} := by
    refine (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hf) ?_).symm
    rw [fr1, finrank_span_singleton fne]
  obtain ⟨g, hgK, hg, hg'⟩ := ex_g h la r hx0 hx
  obtain ⟨p2, r2⟩ := act p' g
  obtain ⟨B2, ⟨M2⟩⟩ := mdl p2
  have hstd2 : M2.Std c.l := by
    have := (ig c).1 _ _ _ _ M' M2 g r2
    rw [hW', line_comap (G' := c.l.cw g⁻¹) (b := Pi.single 0 1) (by rw [← map_mul]; simp)
      (by rw [hg]; exact g_e0 hx0)] at this
    exact this
  have hred2 : h.Red p2 z := by
    obtain ⟨u, y, l0, h1, h2, h3⟩ := hp'
    obtain ⟨u', l'⟩ := en _ _ _ _ h.i p2
    have := ((lc _ _ _ _ h.i ReductionValuativeLifting.isUnit_subtype_comp_discriminant).2.2 _ _ u u' l0 l').2 ⟨g, hgK, r2⟩
    rw [(h.S.pt_iff _ u u').2 this] at h2
    exact ⟨u', y, l', h1, h2, h3⟩
  obtain ⟨θ₂, hθ₂⟩ := ((rc c h).2.2.2.2.2.1 _ _ _ _ M M2 _ _ hp hred2).1 rfl
  obtain ⟨a₁, hK1, hP1, hig⟩ := (ir c h.i h.good).1 _ _ _ _ M M2 θ₂ hM hstd2 hθ₂
  obtain ⟨q, rq⟩ := act p a₁
  obtain ⟨Bq, ⟨N⟩⟩ := mdl q
  have hNstd := std_of M N rq hP1 hM
  obtain ⟨p3, r3⟩ := act p2 a₁⁻¹
  obtain ⟨B3, ⟨M3⟩⟩ := mdl p3
  have hstd3 := std_of M2 M3 r3 (inParabolic_inv hP1) hstd2
  have hig3 : M.IsSameIgusaPoint c.l M3 := (ig c).2.2.2 _ _ _ _ _ _ _ _ N M2 M M3 a₁⁻¹ (c3 _ _ _ rq) r3 hNstd hstd2 (inParabolic_inv hP1)
    (hig _ _ N rq)
  have r3' : Rel a₁ p3 p2 := by simpa using c3 _ _ _ r3
  have rΓ : Rel (a₁ * (g⁻¹ * (d * a) * g) * a₁⁻¹) p3 p3 :=
    c2 _ _ _ _ _ (c2 _ _ _ _ _ r3' (c2 _ _ _ _ _ (c2 _ _ _ _ _ (c3 _ _ _ r2) hrel) r2)) r3
  have hΓ : c.l.InP (a₁ * (g⁻¹ * (d * a) * g) * a₁⁻¹) := by
    apply inParabolic_of_mulVec_mem_span
    have h1 := (ig c).1 _ _ _ _ M3 M3 _ rΓ
    have h2 : (Pi.single 0 1 : Fin c.D.N → Kw c.w) ∈ M3.W c.l := by
      rw [show M3.W c.l = _ from hstd3]; exact Submodule.mem_span_singleton_self _
    rw [h1] at h2
    have h3 : _ ∈ M3.W c.l := h2
    rw [show M3.W c.l = _ from hstd3] at h3
    exact h3
  have hdi : c.l.cw d⁻¹ = diagUniformizerPow c r := by
    have e : c.l.cw d⁻¹ * c.l.cw d = 1 := by rw [← map_mul]; simp
    calc c.l.cw d⁻¹ = c.l.cw d⁻¹ * (c.l.cw d * diagUniformizerPow c r) := by rw [hd, dg_mul_diagUniformizerPow, mul_one]
      _ = _ := by rw [← mul_assoc, e, one_mul]
  have hSl := slope_core c.l (isIntegralMatrix_localComponent c.l hK1.1) (isIntegralMatrix_localComponent c.l (h.i.K.inv_mem hK1).1) hP1 (isIntegralMatrix_localComponent c.l hgK.1)
    (isIntegralMatrix_localComponent c.l (h.i.K.inv_mem hgK).1) (isIntegralMatrix_localComponent c.l ha.1) (isIntegralMatrix_localComponent c.l (h.i.K.inv_mem ha).1)
    (fun i j hi => by rw [map_mul, hg', hd]; exact rows_T hr hx i j hi)
    (fun i => by rw [map_mul, hdi, hg]; exact cols_S hr hx0 hx i) hΓ
  obtain ⟨ν, n1, n2, n3⟩ := diag_conj la hSl
  obtain ⟨p4, r4⟩ := act p3 ν
  obtain ⟨B4, ⟨M4⟩⟩ := mdl p4
  have hstd4 := std_of M3 M4 r4 n1.1 hstd3
  have hig4 : M3.IsSameIgusaPoint c.l M4 := (ig c).2.2.1 _ _ _ _ _ _ ν r4 hstd3 n1
  refine ⟨p4, B4, M4, ⟨_, c2 _ _ _ _ _ (c2 _ _ _ _ _ (c3 _ _ _ r4) rΓ) r4, n2, n3⟩, hstd4, ?_⟩
  obtain ⟨θ₃, t1, t2⟩ := hig3
  obtain ⟨θ₄, t3, t4⟩ := hig4
  exact ⟨_, ReductionValuativeLifting.isoBy_comp t1 t3, fun y hy => by rw [Hom.comp_app, t2 y hy, t4 y hy]⟩
end UnitaryShimuraModels
end
end
