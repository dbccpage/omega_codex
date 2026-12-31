import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Rank.Turn
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.Chain

set_option autoImplicit false

open Filter Topology Matrix Fintype NumberField

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Rank

open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.S TranscendenceDegreeOne TranscendenceDegreeOne.E MumfordTateTateForms.LG
open TranscendenceDegreeOne.E.Rc TranscendenceDegreeOne.E.Cx TranscendenceDegreeOne.E.Cx.Pt
open JetTheory (NameSampleSpace Ren coord nm variableMap₂ pair)

theorem LiftsTranslations.unif {M N : Type} [AddCommGroup M] [AddCommGroup N] [Fintype M]
    [Fintype N] {F : M → N} (h : LiftsTranslations F) {Y : NameSampleSpace → M} (hY : JetTheory.Unif Y) :
    JetTheory.Unif fun ω => F (Y ω) := by
  classical
  obtain ⟨m, E, hE⟩ := h.exists_equiv
  simp only [← hE]
  exact (hY.comp (JetTheory.balanced_equiv E)).comp
    (JetTheory.balanced_hom (AddMonoidHom.fst N (Fin (m + 1))) Prod.fst_surjective)

theorem tendsto_half {U : Filter ℕ} {I : ℕ → ℕ} {t : ℕ → ℝ} {a H : ℝ} (ht : Tendsto t U atTop)
    (h : Tendsto (fun j => I j * a / t j) U (𝓝 (2 * H))) :
    Tendsto (fun j => (I j / 2 : ℕ) * a / t j) U (𝓝 H) := by
  have h₀ : Tendsto (fun j => ((I j % 2 : ℕ) : ℝ) / t j) U (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (.of_forall fun _ => Nat.cast_nonneg _)
      (.of_forall fun _ => Nat.cast_le.2 (Nat.mod_lt _ two_pos).le) ht
  convert (h.sub (h₀.mul_const a)).div_const 2 using 2 with j
  · have : (I j : ℝ) = 2 * (I j / 2 : ℕ) + (I j % 2 : ℕ) := mod_cast (Nat.div_add_mod _ _).symm
    rw [this]
    ring
  · ring

variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}
  [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ}
  [Fact p.Prime] {c : TranscendenceDegreeOne.E.Cx A Φ K l k δ Ax} [Fact l.Prime] {s : Bse c p} {ϱ : ℕ}

theorem unif_coordinates {j u I J ν : ℕ} (hu : s.T.n₁ j = l ^ u) (hI : c.μ' j = l ^ (I + c.J j))
    (hν : u + (I + c.J j) ≤ c.ν j) (hJ : J * ϱ ≤ c.J j)
    {F : ((Uz δ).σ g δ → ZMod (l ^ (u + (I + c.J j)))) → Fin ϱ → ZMod (l ^ ν)}
    (hF : LiftsTranslations F) :
    JetTheory.Unif (pair (fun ω => F fun α => (letterCount₂ (c := c) (s.T.n₁ * c.μ') (Uz δ) j α ω : ℕ))
      fun ω (y : Fin J × Fin ϱ) =>
        (((FH.cl c (y.2 + ϱ * y.1) j ω).valMinAbs : ℤ) : ZMod (l ^ (I / 2)))) := by
  let f := ZMod.castHom (pow_dvd_pow l (Nat.div_le_self I 2)) (ZMod (l ^ (I / 2)))
  convert (hF.prodMap (f.toAddMonoidHom.compLeft (Fin J × Fin ϱ))
    (ZMod.ringHom_surjective f).comp_left).unif (FH.uni hu hI hν hJ (N := s.T.n₁ * c.μ') rfl) using 1
  exact funext fun ω => Prod.ext rfl (funext fun y => (map_intCast f _).symm)

open scoped Classical in
theorem nonempty_chainData_of_adapted {T : Trn s.π s.lam ϱ} {χ : s.Cut} (kf : s.Kf) (spt : T.Spt χ)
    (nea : χ.Nea χ.Λ) (eq : T.Eq χ) (low : T.Low χ) (mv : T.ChangesOneShortColumn χ) {u I : ℕ → ℕ}
    (e : ∀ᶠ j in c.UU, s.T.n₁ j = l ^ u j ∧ c.μ' j = l ^ (I j + c.J j) ∧
      u j + (I j + c.J j) ≤ c.ν j ∧ l ^ c.J j ≤ c.τ j)
    {F : ∀ j, ((Uz δ).σ g δ → ZMod (l ^ (u j + (I j + c.J j)))) →
      Fin ϱ → ZMod (l ^ ((I j + c.J j) / 2))}
    (hF : ∀ᶠ j in c.UU, Adapted T j (u j) (F j)) :
    Nonempty (Chn c.g.m s.π.io s.π.r l ϱ (2 * card χ.J) (k * s.h.s2) s.η) := by
  obtain ⟨D, -, cn, bar, um, -, pc, tw⟩ := spt
  have eI : ∀ᶠ j in c.UU, I j / 2 ≤ c.ν j := e.mono fun _ e => by omega
  obtain ⟨h, bud, hQ⟩ := FH.exists_growth_bound_sequence s eI
  have lo := kf.par _ _ (FH.eventually_levelMap_local_and_entropy_le c s.T.n₁)
  have hw := kf.hw _ s.N s.dj
  have mem : ∀ y ∈ D, (y ⊞₂ χ.Λ.bar s.lo) ⊞₂ (χ.Λ.bar (s.hw s.N.G) ⊞₂ χ.Λ.bar s.lo) ∈ D :=
    fun y m => cn.box (cn.box m (bar _ lo.1 lo.2.1))
      (cn.box (bar _ hw.1 hw.2.1) (bar _ lo.1 lo.2.1))
  refine ⟨{
    R := Fin ϱ
    Γ := fun a => Pi.single a 1
    ind := Pi.linearIndependent_single_one _ _
    t := c.lg
    t_top := c.tendsto_logScale_atTop₃
    ν := fun j => (I j + c.J j) / 2
    s := fun _ => 0
    I := fun j => I j / 2
    le := fun a => (c.J_top.eventually_ge_atTop (2 * a)).mono fun _ _ => by omega
    H_eq := tendsto_half c.tendsto_logScale_atTop₃
      (mul_assoc (2 : ℝ) _ _ ▸ FH.lim s (e.mono fun _ e => ⟨e.2.1, e.2.2.2⟩))
    h := h
    bud := bud
    Z := fun j ω => F j fun α => (letterCount₂ (c := c) (s.T.n₁ * c.μ') (Uz δ) j α ω : ℕ)
    X := fun j y ω => (FH.cl c (y.2 + ϱ * y.1) j ω).valMinAbs
    uni := fun J => by
      filter_upwards [e, c.J_top.eventually_ge_atTop (J * ϱ), hF] with j e hJ hF
      convert unif_coordinates e.1 e.2.1 e.2.2.1 hJ hF.1
    o := fun _ => s.π.o
    w := fun _ => s.π.w
    ι := fun _ => χ.Λ.I c.F₁
    M := fun a => T.M χ a (χ.um χ.Λ)
    M₀ := T.M χ none (χ.Λ.bar s.T.u)
    near := le_trans (pow_le_pow_left₀ dist_nonneg
      (((tw none).1.2 _ (mem _ (bar _ s.T.mem.1 s.T.mem.2)) _ (mem _ um)).1.trans_le
        ((dist_box_left _ _ _).trans (dist_box_left _ _ _))) 2) (nea.1.trans_eq (by ring))
    low := fun f => low (fun j x => f j (F j fun α => (x α : ℕ))) _ rfl
    one := fun ch Y a b y => (eq a Y _ ((y.and (FH.ent c (Fin ϱ) eI)).mono fun j x =>
      ⟨x.1.1, (U.Sh.H_card x.1.1).trans (by simpa using x.2)⟩)).2 ch
        (hQ.mono fun j x => (b j).trans x)
    mv := fun J i a => ?_ }⟩
  obtain ⟨v, hv⟩ := Filter.skolem.1 (hF.mono fun j x => Classical.skolem.1 fun σ => x.2 σ a)
  obtain ⟨r, hr⟩ := (e.mono fun j x => FH.neg_ex (a := c.nl j (.inr (Fin.ofNat _ (a + ϱ * i))))
    (show 2 ≤ c.μ' j from x.2.1 ▸
      Nat.one_lt_pow (by have := NeZero.pos (c.J j); omega) c.std.1.one_lt)).choice
  have m := mv a (a + ϱ * i) r _ _ ((hr.and hv).mono fun j x => ⟨x.1.1, fun σ => (x.2 σ).2 _ _⟩) rfl
  rw [← s.law.op_one (T.M χ a (χ.um χ.Λ)), TranscendenceDegreeOne.E.Cx.Pt.Loc.sheetwiseRightProduct] at m
  refine ⟨_, fun _ => 1, _, _, _,
    s.law.quasiIso_of_unit _ (fun _ => 1) (.of_forall fun _ => ⟨mul_one _, mul_one _⟩), ?_, ?_, ?_, m, ?_⟩
  · refine UltrafilterModuleSystem.AsymptoticMatrixCondition.mx (.of_forall fun j x y q => ?_) (.of_eq (.of_forall fun _ => rfl))
    obtain ⟨q, q₂⟩ := Prod.mk.inj q
    obtain ⟨q, q₁⟩ := Prod.mk.inj q
    rw [q₂] at q
    obtain ⟨q, q₀⟩ := Prod.mk.inj q
    exact Prod.ext (Prod.ext (Prod.ext (by simpa using q) q₀) q₁) q₂
  · exact fun j x y q => by simp only [(equivFin _).injective (Fin.ext q)]
  · rw [s.law.op_one]
    exact ((UltrafilterModuleSystem.directSumLaws_of_laws s.law).ex _ (fun _ x => equivFin _ x) fun _ _ _ q =>
      (equivFin _).injective (Fin.ext q)).1 (pc _ ((tw a).2.1 _ (mem _ um)))
  filter_upwards [e, hr, hv, c.J_top.eventually_ge_atTop ((J + i + 1) * ϱ)] with j e hr hv hJ x
  have fixed : ∀ β y, y ≠ .inr (Fin.ofNat _ (a + ϱ * i)) →
      ∀ ω, coord β (c.nl j y) ((r j).1.symm ω) = coord β (c.nl j y) ω := fun β y q =>
    congrFun (JetTheory.Renaming.varMove_eq_of_disjoint hr.1 (J := {nm β (c.nl j y)})
      (Finset.disjoint_singleton.2 fun z => q ((c.nl j).injective (congrArg Prod.snd z :)).symm)
      (JetTheory.Vars.dependsOn_coord _ _))
  have t := FH.translation_action_formula (a + ϱ * i) j
    (s.T.n₁ j • fun x' => PadicInt.toZModPow (c.ν j) (v j (χ.Λ.sh j x.2.1) x'))
  obtain ⟨α, hα⟩ := (hv (χ.Λ.sh j x.2.1)).1
  refine ⟨⟨α, funext fun ω => ?_⟩, fun y hy => funext fun ω => ?_⟩
  · have sum (x' : Fin ϱ) : ∑ a', α a' * (Pi.single a' 1 : Fin ϱ → ℤ_[l]) x' = α x' := by
      simp [Pi.single_apply]
    simp only [sum, pow_zero, one_mul]
    refine Eq.trans (congrArg (F j) (funext fun x' => ?_)) (hα _ _)
    refine Eq.trans ?_ (FH.key e.1 e.2.1 e.2.2.1 _ _ _)
    exact congrArg
      (fun z : c.Zn j => ((z.val % (s.T.n₁ j * c.μ' j) : ℕ) : ZMod (l ^ (u j + (I j + c.J j)))))
      ((fixed _ _ (by simp) _).trans ((t ω).1 x'))
  · split_ifs with q
    · subst q
      refine (congrArg ZMod.valMinAbs ((congrFun hr.2 _).trans (congrArg _ ((t ω).2 _)))).trans
        (ZMod.valMinAbs_neg_of_ne_half fun z => ?_)
      have : Odd (c.μ' j) := e.2.1 ▸ c.std.2.1.b_dvd.1.pow
      exact Nat.not_even_iff_odd.2 this ⟨_, z.symm.trans (two_mul _)⟩
    · exact congrArg ZMod.valMinAbs ((fixed _ _ (fun z => q
        (FH.col_inj (y' := (i, a)) hJ (by omega) (by simp) (Sum.inr.inj z))) _).trans ((t ω).2 _))

end MainClauses.AnabelianReciprocity.ProP.Bound.Rank
