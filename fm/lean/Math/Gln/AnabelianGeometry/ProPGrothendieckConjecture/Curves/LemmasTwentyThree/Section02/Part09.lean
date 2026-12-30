import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part20

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative ProPGrothendieck.CurveTowers.T
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield Kv CentralizerFixesRootsOfUnity)
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup)
open ProPGrothendieck.CurveTowers.T.B (IsClassKillingSubgroup InertialCentralizer InertialCentralizerPResidual IsUnbranchedOverDisc ForAllTowersWithSubfield)
open AbsoluteGrothendieck.L0 (Qb)
theorem lt_of (lu : K.SmoothLayersFormModPower) : CuspidalLocalTowerLemma := by
  intro p _ Y T v D ζ U X na vc hζ sm l N I hU _ _ hI dx
  obtain rfl : U = l.U := OpenSubgroup.toSubgroup_injective hU
  obtain ⟨⟨I₀, i1, i2, -⟩, dc, ly, -⟩ := lu p Y T v D ζ _ X na vc hζ sm
  have mI : ∀ d, d ∈ I ↔ d ∈ DistinguishedElements T v ∧ d ∈ l.U := fun d => Set.ext_iff.1 hI d
  have ci : IsClosed (I : Set Y.Q) := by rw [hI, ← i1]; exact i2.inter l.U.isClosed
  have : CompactSpace I := isCompact_iff_compactSpace.1 ci.isCompact
  refine ⟨fun f => ?_, fun c => ?_⟩
  · obtain ⟨g, _, _, _, -⟩ := T.curveCondition
    let x : fx (Qb p) T.af ⊤ := algebraMap (RatFunc (Qb p)) _ RatFunc.X
    exact B.lt_ex N v D ci (fun u m k hk => l.cl.2.2.conj_mem ⟨k, l.cl.1.1 hk⟩ hk ⟨u, ((mI u).1 m).2⟩) (fun d m => dc d (l.cl.1.1 m)) x.2
      ((transcendental_algebraMap_iff (algebraMap (fx (Qb p) T.af ⊤) T.KK).injective).2 ((transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) _).injective).2 RatFunc.transcendental_X)) f
  obtain ⟨c1, c2, c3, c4, -⟩ := c.ok
  have rg : ∀ z, z ∈ fx (Qb p) T.af l.K ↔ ∃ a, c.ι a = z := fun z => by rw [← c3]; rfl
  have ke : ∀ d, c.π d = 1 → d.1 ∈ l.K := fun d e => B.lt_gal (T := T) l.cl.2.1 fun z m => by
    obtain ⟨a, rfl⟩ := (rg z).1 m
    rw [← (c4 a).1, e, map_one, RingAut.one_apply]
  refine ⟨c2.forall.2 fun d a h => ?_, SetLike.ext fun z => ⟨?_, fun m => ?_⟩, fun H e O hH kl hO => ?_⟩
  · rw [(c4 _).2.1, map_sub, (c4 a).1]
    exact ((mI d).1 d.2).1 _ ((c4 a).2.1 ▸ h)
  · rintro ⟨a, m, rfl⟩
    exact (tower_mem_fixedField_iff T _ _).2 (sup_le (c := (MulAction.stabilizer _ (c.ι a)).comap T.af) (fun d o => ((c4 a).1 ⟨d, o⟩).symm.trans (congrArg c.ι ((B.mem_fixedField_iff_forall_action c.T'.lin _ _).1 m _ trivial)))
      fun d o => (tower_mem_fixedField_iff T _ _).1 ((rg _).2 ⟨a, rfl⟩) d o)
  · rw [tower_mem_fixedField_iff] at m
    obtain ⟨a, rfl⟩ := (rg z).1 ((tower_mem_fixedField_iff T _ _).2 fun d o => m d (Subgroup.mem_sup_right o))
    exact ⟨a, (B.mem_fixedField_iff_forall_action c.T'.lin _ _).2 (c2.forall.2 fun d _ => c.ι.injective (((c4 a).1 d).trans (m d (Subgroup.mem_sup_left d.2)))), rfl⟩
  have kh : c.π.ker ≤ H.toSubgroup.subgroupOf I := fun d o => kl.1 (ke d o)
  have mO : ∀ d, d ∈ H.toSubgroup.subgroupOf I ↔ c.π d ∈ O := fun d => by rw [hO, ← Subgroup.mem_comap, Subgroup.comap_map_eq_self kh]
  let j : H.toSubgroup.subgroupOf I →* H.toSubgroup := (I.subtype.comp (Subgroup.subtype _)).codRestrict _ fun d => d.2
  obtain ⟨e', ce, he⟩ := A.P.exists_continuous_hom_descend c1 c2 (H.isClosed.preimage continuous_subtype_val) mO (e.comp j) (kl.2.1.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)) fun d o => kl.2.2 _ (ke _ o)
  have on : ∀ d' : O, ∃ d : H.toSubgroup.subgroupOf I, d'.1 = c.π d := fun d' => (c2 d').elim fun d o => ⟨⟨d, (mO d).2 (o ▸ d'.2)⟩, o.symm⟩
  have km : ∀ m y, Km T ζ e m y → ∃ y', c.ι y' = y ∧ L.Km c.T' ζ e' m y' := fun m y h => by
    obtain ⟨a, rfl⟩ := (rg y).1 ((tower_mem_fixedField_iff T _ _).2 fun d o => (h.2 ⟨d, kl.1 o⟩).trans (by rw [kl.2.2 _ o, pow_appr_eq_pow_of_toZModPow_eq (a := 0) (hζ m).1.pow_eq_one (by simp), pow_zero, one_smul]))
    refine ⟨a, rfl, fun o => h.1 (by rw [o, map_zero]), fun d' => c.ι.injective ?_⟩
    obtain ⟨d, o⟩ := on d'
    show c.ι _ = c.ι _
    rw [he d d' o, o, (c4 a).1, map_smul]
    exact h.2 (j d)
  refine ⟨hO ▸ A.P.isOpen_map_of_ker_le c1 c2 (H.comap I.subtype continuous_subtype_val) kh, by rw [hO, Subgroup.index_map_eq _ c2 kh]; rfl, e', ce, fun d d' h a b => (he ⟨d, show d.1 ∈ H from b ▸ h.2⟩ d' a).trans (congrArg e (Subtype.ext b.symm)), km, fun ξ ρ ld => ?_⟩
  obtain ⟨s, hs⟩ := (ly H hH).1
  obtain ⟨-, -, lz, ku⟩ := lu p Y T v D ζ H s na vc hζ hs
  obtain ⟨m₀, h₀⟩ := ld.2.exists
  obtain ⟨y₀, k₀⟩ := (ku e m₀ ld.1).1
  obtain ⟨a₀, rfl, -⟩ := km _ _ k₀
  have im : ∀ (m : ℕ) a, c.ι (p ^ m * c.D' a / a) = p ^ m * D (c.ι a) / c.ι a := fun m a => by rw [map_div₀, map_mul, map_pow, map_natCast, (c4 a).2.2]
  have l₀ := h₀ _ k₀
  have hp : v p < 1 := by
    rw [← map_natCast (algebraMap (Qb p) _), vc, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have tz := (tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg p) hp).mul_const (v (D s))
  rw [zero_mul] at tz
  refine ⟨_, (im m₀ a₀).symm ▸ l₀, ce, (ld.2.and (tz.eventually_lt_const ((v.nonneg _).trans_lt l₀))).mono fun m ⟨h1, h2⟩ y' hy => ?_⟩
  obtain ⟨y, ky⟩ := (ku e m ld.1).1
  have y0 := ky.1
  have w0 : c.ι y' ≠ 0 := (map_ne_zero _).2 hy.1
  let W : OpenSubgroup Y.Q := ⟨(MulAction.stabilizer _ (c.ι y' / y)).comap T.af, T.lin.2 _⟩
  have sw := (lz (H ⊓ W) inf_le_left).2 fun d o => ⟨o.2, show T.af d _ = _ by
    let d₁ : H.toSubgroup.subgroupOf I := ⟨⟨d, (mI d).2 ⟨o.1, hH o.2⟩⟩, o.2⟩
    have := congrArg c.ι (hy.2 ⟨_, (mO _).1 d₁.2⟩)
    rw [(c4 _).1, map_smul, he d₁ _ rfl] at this
    rw [map_div₀, ky.2 ⟨d, o.2⟩]
    refine (congrArg (· / _) this).trans ?_
    rw [Algebra.smul_def, Algebra.smul_def]
    exact mul_div_mul_left _ _ ((map_ne_zero _).2 (pow_ne_zero _ ((hζ m).1.ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))))⟩
  have g := (kummerBound_le sw ((tower_mem_fixedField_iff T _ _).2 fun d o => o.2) (div_ne_zero w0 y0) (p ^ m)).trans_lt (by rwa [map_mul, map_pow])
  rw [(c4 _).2.1, map_sub, im, im]
  have e1 : (p : T.KK) ^ m * D (c.ι y') / c.ι y' - p ^ m₀ * D (c.ι a₀) / c.ι a₀ = p ^ m * D (c.ι y' / y) / (c.ι y' / y) + ((p ^ m * D y / y - ξ) + -(p ^ m₀ * D (c.ι a₀) / c.ι a₀ - ξ)) := by
    rw [D.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [e1]
  exact (na _ _).trans_lt (max_lt g ((na _ _).trans_lt (max_lt (h1 y ky) (by rwa [v.map_neg]))))
end ProPGrothendieck.CurveTowers.W
