import Gln.ArtinConjecture.AllFields.PatchedComplexes.Cyclicity.AtPoint
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.InitialPointDefs
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.PatchedComplexes.RingTheory.Main
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n : ℕ} {O Γ R : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [IsCNL R] [PComplete p R]

theorem exists_measure (𝔞 : Ideal R) (m : (F.G → ℤ_[p]) → R) (add : ∀ f f', S.IsFn f → S.IsFn f' → m (f + f') - (m f + m f') ∈ 𝔞) :
    ∃ μ : Iwasawa R S.LevelClassGroup, ∀ f, S.IsFn f → m f - S.int μ f ∈ 𝔞 := by
  let π := Ideal.Quotient.mk 𝔞
  have := complete_of_finite (I := maximalIdeal R) inferInstance (.of_surjective π Ideal.Quotient.mk_surjective)
  have : PComplete p (R ⧸ 𝔞) := .of_mem ((maximalIdeal R).map π) (Ideal.mem_map_of_mem π (PComplete.mem_maximalIdeal p R))
  obtain ⟨μ, h⟩ := LocalRingTheory.exists_iwasawa_eq_mom (.mk' (fun f : C(S.LevelClassGroup, ℤ_[p]) => π (m (f ∘ S.toCl))) fun f f' => Ideal.Quotient.eq.2 (add _ _ ⟨f, rfl⟩ ⟨f', rfl⟩))
  obtain ⟨μ, rfl⟩ := mapCoeff_surjective Ideal.Quotient.mk_surjective μ
  refine ⟨μ, fun f hf => Ideal.Quotient.eq.1 ?_⟩
  rw [map_int _ hf]
  obtain ⟨c, rfl⟩ := hf
  rw [int_comp, ← h]; rfl

theorem isCyc_one (hS : S.Ample) [IsCM R] {y : Pt O (S.Tor 1) R} (fl : y.Flat) (le : S.GlobalCharacterIdeal O 0 ≤ y.centre) : IsCyc S y ((S.GlobalCharacterIdeal O 0).map y) :=
  LocalRingTheory.cyc_one hS fl le

theorem IsCyc.map {R' : Type} [CommRing R'] [IsCNL R'] [IsCM R] [IsCM R'] {y : Pt O (S.Tor N) R} {𝔞 : Ideal R} (h : IsCyc S y 𝔞) {g : R →+* R'}
    (fl : g.Flat) (ne : 𝔞.map g ≠ ⊤) : IsCyc S (y.map g) (𝔞.map g) := LocalRingTheory.cyc_map h fl ne

variable {R₀ : Type} [CommRing R₀] [IsCNL R₀] (δ : S.Tor (n + 2) →ₜ* Γ) (y : Pt O Γ R) (y₀ : Pt O (S.Tor (n + 1)) R₀) (ι : R₀ →+* R)

structure IsOverStalk : Prop where
  full : S.Ample
  par : IsPar δ
  stalk : IsStalk p y (residue R)
  stalk₀ : IsStalk p y₀ (residue R₀)
  loc : IsLocalHom ι
  comm : y₀.map ι = y.pull (δ.comp (S.trunc _))
  global : S.GlobalCharacterIdeal O (Fin.last _) ≤ (y.pull δ).centre

variable {δ y y₀ ι} [FFinite p R] [FFinite p R₀] {𝔞₀ : Ideal R₀} {𝔞 W : Ideal R} {μ : Iwasawa R S.LevelClassGroup} {e : Bool}

theorem IsOverStalk.stalkOverLowerTorus_of_isOverStalk (o : IsOverStalk δ y y₀ ι) : LocalRingTheory.Ov δ y y₀ ι :=
  ⟨o.full, o.par, ⟨Common.isPatch o.stalk.etale, Common.isPatch o.stalk₀.etale, fun t => (RingHom.congr_fun o.comm (of O t)).trans (congrArg y (push_of ..)),
    PComplete.mem_maximalIdeal p R⟩, o.loc, LocalRingTheory.map_IU_last_eq_AI δ y ▸ Ideal.map_le_of_le_comap o.global⟩

theorem IsOverStalk.rung (o : IsOverStalk δ y y₀ ι) (cyc : IsCyc S y₀ 𝔞₀)
    {A : Type} [CommRing A] {r : ℕ} {Y X : Cx A} {Φ : Frame r Y X} {u : Fin (r + 1) → A} {g j : ℤ} {Z dZ} {z : Φ.FrameOperator} {bound}
    (h : Φ.Laws p u g Z dZ) (sp : IsSplit (Φ.incl false) Φ.proj) (hz : z.IsZeta p u g) (pol : z.IsPolar p u g bound)
    {x : A →+* R} (et : PEtale p x) {b : Fin (r + 1) → S.H} (hb : S.IsUBasis b) (hu : ∀ a, x (u a) = y.chr (δ (S.emb (Fin.last _) (b a))) - 1)
    {v : End Y → R} (one : OperatorCalculus.OneModule x (End.of z.onE) j) (df : OperatorCalculus.Defines x (maximalIdeal R) (End.of z.onE) j (𝔞₀.map ι) v)
    (hZ : ∀ s, v (Z s) - S.int μ (fun g => if s = e then 1 else F.ε g) ∈ 𝔞₀.map ι ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map (y.pull δ))
    (hdZ : ∀ a, v (dZ a) - S.der μ (S.kummerClass (b a)) ∈ 𝔞₀.map ι ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map (y.pull δ))
    (hW : W = (maximalIdeal R₀).map ι ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map (y.pull δ) ⊔ (tors O Γ).map y)
    (mem : S.int μ 1 ∈ maximalIdeal R) (mem' : S.int μ F.dε ∈ maximalIdeal R) (un : ∃ a ∈ S.U, IsUnit (S.der μ (S.kummerClass a)))
    (reg : Reg W (S.int μ 1)) (reg' : Reg (W ⊔ Ideal.span {S.int μ 1}) (S.int μ F.dε)) :
    ∃ 𝔞 v', OperatorCalculus.OneModule x (End.of z.onX) (j - g) ∧ OperatorCalculus.Defines x (maximalIdeal R) (End.of z.onX) (j - g) 𝔞 v' ∧
      IsRankStep S (fun a => (y.chr (δ (S.emb (Fin.last _) a)) : R)) e (S.int μ) (𝔞₀.map ι) 𝔞 ∧
      ∀ f : Φ.FrameOperator, f.IsBdry u g → v' f.onX - v f.onE ∈ 𝔞 ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map (y.pull δ) := by
  have fl := o.stalk.flat
  replace o := o.stalkOverLowerTorus_of_isOverStalk
  obtain ⟨b, bas, rfl⟩ := LocalRingTheory.exists_bas hb
  replace hu : x ∘ u = fun i => LocalRingTheory.onU δ y (b i) - 1 := funext hu
  rw [LocalRingTheory.map_IU_last_eq_AI] at hZ hdZ hW ⊢
  have := LocalRingTheory.loc_quot (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (o.map_le cyc.ne))
  obtain ⟨𝔯, h𝔯⟩ : ∃ 𝔯, 𝔯 = 𝔞₀.map ι ⊔ LocalRingTheory.AugmentationIdeal₃ (LocalRingTheory.onU δ y) := ⟨_, rfl⟩
  rw [← h𝔯] at hZ hdZ
  have sim := o.simple cyc h𝔯 hW mem mem' reg reg' bas.order
  have lin := bas.lin o.full μ (I := maximalIdeal R) o.tower.p_mem _ o.le o.rel.ne fun a => sup_le (o.map_le cyc.ne) o.le (h𝔯.le (hdZ a))
  have hε : S.int μ (fun g => F.ε g) = S.int μ 1 + F.q * S.int μ F.dε := by
    rw [show (fun g => (F.ε g : ℤ_[p])) = 1 + (F.q : ℤ_[p]) • F.dε from funext F.ε_eq, isFn_one.int_add μ (isFn_dε.smul _), isFn_dε.int_smul, map_natCast]
  have h1 : S.int μ (fun _ => 1) = S.int μ 1 := rfl
  obtain ⟨hL, L', hL', hq⟩ : v (Z false) - (S.int μ 1 + if e then F.q * S.int μ F.dε else 0) ∈ 𝔯 ∧
      ∃ L', (∀ I : Ideal R, L' ∈ I ↔ S.int μ F.dε ∈ I) ∧ v (Z true) - v (Z false) - F.q * L' ∈ 𝔯 := by
    cases e <;> simp [hε, h1] at hZ <;> refine ⟨by simpa using hZ.1, ?_⟩
    · exact ⟨_, fun _ => .rfl, OneModule₂.mem_eq (𝔯.sub_mem hZ.2 hZ.1) (by ring)⟩
    · exact ⟨_, fun I => I.neg_mem_iff, OneModule₂.mem_eq (𝔯.sub_mem hZ.2 hZ.1) (by ring)⟩
  have hp : (S.int μ 1 + if e then F.q * S.int μ F.dε else 0) - S.int μ 1 ∈ 𝔯 ⊔ Ideal.span {(p : R)} := by
    obtain ⟨k, k0, hk⟩ := F.q_spec
    rw [add_sub_cancel_left, hk, Nat.cast_pow]
    split
    exacts [Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ OneModule₂.self_mem k k0), Ideal.zero_mem _]
  obtain ⟨a, ha, un⟩ := un
  have d := (sim _ 0 (v (Z false)) L' (fun a => v (dZ a)) (OneModule₂.mem_eq (Ideal.add_mem _ hp (Ideal.mem_sup_left hL)) (by ring)) hL' (hdZ 0) (by
    by_contra! k
    obtain ⟨c, -, e⟩ := lin ⟨a, ha⟩
    exact (LocalRingTheory.mem_congr e _ le_rfl).2 (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (k i)) un))
  have d' := sim S.U (b 0) _ _ (fun a => S.der μ (S.kummerClass a)) hp (fun _ => .rfl) (by simp) ⟨⟨a, ha⟩, un⟩
  have U := o.units bas hu fl
  obtain ⟨𝔞, v', df', -, bd, st⟩ := h.step sp hz pol et U one df (o.units_quot bas 𝔞₀ hu (LocalRingTheory.reg_flat o.flat_cm.1 cyc.reg))
    (h𝔯.trans (congrArg _ (o.span_eq bas hu).symm)) d.1 hq
  obtain ⟨one', st⟩ := st (.inr d.2)
  refine ⟨𝔞, v', one', df', ?_, fun f hf => ?_⟩
  · rw [hu] at st U
    have := LocalRingTheory.step_congr (st.reindex U.toIsRoot d.1 (u' := fun a => LocalRingTheory.onU δ y a - 1) (σ' := b 0) (dL' := fun a => S.der μ (S.kummerClass a)) rfl
      (bas.lin o.full μ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert _ _))) _ (le_sup_of_le_left (le_sup_right.trans h𝔯.ge)) o.rel.ne
        fun a => Ideal.mem_sup_left (hdZ a))) hL hL'
    subst h𝔯
    exact ⟨b 0, bas.order, d'.1, d'.2, this⟩
  · obtain ⟨a, -, un⟩ := d.1.unit
    rw [← o.span_eq bas hu]
    exact sup_le_sup_left (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_range_self a))) 𝔞 ((st.quot a un).ge (bd f hf))

theorem IsOverStalk.isCyc (o : IsOverStalk δ y y₀ ι) (cyc : IsCyc S y₀ 𝔞₀)
    (h : IsRankStep S (fun a => (y.chr (δ (S.emb (Fin.last _) a)) : R)) e (S.int μ) (𝔞₀.map ι) 𝔞)
    (central : ∀ a ∈ S.U, (y.chr (δ fun _ => a) : R) - 1 ∈ 𝔞) : IsCyc S (y.pull δ) 𝔞 :=
  let ⟨_, hσ, d, _, st⟩ := h
  o.stalkOverLowerTorus_of_isOverStalk.isCyc cyc rfl hσ d st central

theorem IsOverStalk.circ (o : IsOverStalk δ y y₀ ι) (cyc : IsCyc S y₀ 𝔞₀)
    (h : IsRankStep S (fun a => (y.chr (δ (S.emb (Fin.last _) a)) : R)) e (S.int μ) (𝔞₀.map ι) 𝔞)
    (central : ∀ a ∈ S.U, (y.chr (δ fun _ => a) : R) - 1 ∈ 𝔞) {J : Ideal R} (hJ : J = 𝔞 ⊔ (tors O _).map (y.pull δ)) :
    IsCM (R ⧸ J) ∧ Reg J (p : R) ∧ ∀ a ∈ S.U, IsUnit (S.der μ (S.kummerClass a)) → ∀ t : R, t = y.chr (δ (S.emb (Fin.last _) a)) - 1 →
      ∃ γ, Ann J t γ ∧ Ann J γ t ∧ J ⊔ Ideal.span {t, γ} = J ⊔ Ideal.span {t, S.int μ F.dε} :=
  let ⟨_, hσ, d, reg, st⟩ := h
  let ⟨h1, h2, h3⟩ := o.stalkOverLowerTorus_of_isOverStalk.circ cyc rfl hσ d st central reg hJ
  ⟨h1, h2, fun a ha => h3 ⟨a, ha⟩⟩

end ArtinAllFields.CyclicPatchedModules
