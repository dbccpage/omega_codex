import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Masses.ChangeOfLevel
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Tower
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Restriction
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SymbolVanishing
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Agreement
import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability.CompleteNoetherian
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.Level
import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPoints
noncomputable section
namespace ArtinAllFields.EisensteinLadder.MassSymbols
open ArtinSoluble Gal IsLocalRing EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {Th : Theory E O} {n m j : ℕ} {A : Set (Place p)} {S T V : F.Lev} {γ : 𝔾 p → ℤ_[p]} {f : 𝔾 p → ℤ} {ψ : F.G → ZMod p}

section
variable [IsLocalRing R] [IsArtinianRing R] [Algebra O R] {P : GPt F (n + 1) R} (X : Ctx Th n m) (hm : 0 < m) (hj : ¬ p ∣ j)
  (res : Function.Surjective ((residue R).comp (algebraMap O R))) (pt : IsLocPt (.std F A) S P) (t : P.t (.last n) = 0)
include X hm hj res pt t

theorem massSymbolsVanish_of_isDeep (st : IsStable F.G A) (deep : S.IsDeep) (hγ : (fun g : F.G => γ g) ∈ S.homs ℤ_[p]) (onto : ∃ g ∈ F.G, γ g = 1) (al : S.set ⊆ nonvanishingPlaces γ F)
    (star : ∀ w ∈ S, ∀ g ∈ w.D ⊓ F.G, (p : ℤ_[p]) ∣ γ g) (thin : ∀ w ∈ pPlaces p, ∃ g : F.G, ↑g ∈ w.D ∧ F.σ g ≠ 0 ∧ (P.x g).y = 1 ∧ γ g = 0) :
    MassSymbolsVanish Th m j A γ P := by
  obtain ⟨G₀, gal, un, ker⟩ := exists_kernel pt
  let φ : F.G →* Ot P.t := ⟨⟨fun g => Ot.of _ (P.x g).y, by rw [pt.one]; rfl⟩, fun g h => by simp only [pt.mul]; rfl⟩
  have eq (g h : F.G) (m : ↑(g⁻¹ * h) ∈ G₀) : φ h = φ g := by rw [← mul_inv_cancel_left g h, map_mul, show φ (g⁻¹ * h) = 1 from (ker _).1 m, mul_one]
  have := FieldTowers₂.finiteIndex gal
  obtain ⟨a, ha⟩ := gal.pow_mem
  obtain ⟨b, hb⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›
  obtain ⟨k, hk, fin⟩ := ((Filter.eventually_gt_atTop (a + b)).and (Filter.eventually_all.2 fun q : F.G ⧸ G₀.subgroupOf F.G =>
    Filter.eventually_atTop.2 (exists_end Th res P.t (P.x q.out).y hm))).exists
  have nil : maximalIdeal R ^ k = ⊥ := pow_eq_zero_of_le (by omega) hb
  suffices ∀ K, Descends S γ G₀ k K → ∀ Q : GPt K (n + 1) R, Over A S P Q → MassSymbolsVanish Th m j A γ Q by
    exact @this F (descends deep hγ onto al star ⟨gal, un, by simpa only [← ker] using! thin⟩ (by omega) fun g m => by
      rw [← pow_mul_pow_sub p (show a ≤ k by omega), pow_mul]; exact pow_mem (ha g m) _) P (.refl pt)
  intro K D
  induction D with
  | fan ψ K s pu ke fr _ ih =>
    intro Q o
    choose Q' r o' using fun a => o.step st nil (s a) (pu a)
    exact dies_of_actsFreely X hj (FieldTowers₂.deep_above deep o.le) (al.trans (nonvanishingPlaces_eq_and_isStable hγ o.le).1.ge) r (fun a => (o' a).pt) (fun a => by rwa [(o' a).t]) ke fr fun a => ih a _ (o' a)
  | @done K e =>
    intro Q o T τ f ax te
    obtain ⟨s, hs, bl, wt⟩ := exists_sym j τ X ax te
    obtain ⟨hom, ⟨g, mg, one⟩, -⟩ := axis_iff.1 ax
    lift g to K.G using mg
    refine ⟨X.ord τ γ j f ax te, s, hs, fun y u v => fin (Fld.res o.le g) τ s bl wt _ hom ⟨g, one⟩ (fun w m g d => e.wild w m g ⟨d, g.2⟩)
      (fun w g d => e.inertia w g ⟨d, g.2⟩) y u ?_ ?_ fun h a d => ?_⟩ <;> rw [v]
    · exact o.t
    · funext w
      by_cases c : Deep w ∧ w.place ∈ S
      exacts [funext fun i => nil.le (o.η w k (e.pow_dvd_ramDeg _ c.2 c.1.not_wild) (Ideal.subset_span ⟨i, rfl⟩)), o.pt.η_zero w c]
    rw [o.x]
    change φ _ = φ _ ^ a
    rw [← eq (Fld.res o.le g : F.G ⧸ G₀.subgroupOf F.G).out (Fld.res o.le g) ((QuotientGroup.eq (s := G₀.subgroupOf F.G)).1 (QuotientGroup.out_eq' _)), ← map_pow]
    have ad : FieldTowers₂.IsAdd fun g : K.G => γ g := hom.1
    refine eq _ _ (e.cyclic ((g ^ a)⁻¹ * h).1 ((g ^ a)⁻¹ * h).2 (d.trans (Eq.dvd ?_)))
    have u := ad.pow g a
    rw [nsmul_eq_mul, one] at u
    linear_combination u - ad (g ^ a)⁻¹ h - ad.inv (g ^ a)

theorem dead_p_mul_nu {Z γ' W} (c : IsCross S T γ Z V γ') (le : T ≤ W) (τ : Site Th n A W) (ax : Axis W γ) (te : IsTestFn W f)
    (z : ∀ g : F.G, BaseChange₃.bar γ' g = 0 → f g = 0) (thin : ∀ v, Wild v → ∃ g ∈ Dec v, F.σ g ≠ 0 ∧ (P.x g).y = 1 ∧ γ g = 0) :
    SymbolVanishesAt m τ P (p * nu Th γ j f τ.Γ.x) := by
  have f1 := (base τ).f1
  have hom := (axis_iff.1 c.axis).1
  choose K s mem onto sp using fun a : {a : ZMod p // a ≠ 0} => cross_step c f1 (fun w m => τ.Γ.ready.deep w (le m)) a
  replace mem a := T.homs_mono le (mem a)
  rw [nu_fan X.H X.hA f1 (τ.onChain X.H) ax hj te Subtype.val_injective s mem fun g o =>
    ⟨⟨_, div_ne_zero (mt (z g) o) (neg_ne_zero.2 (mt (ZMod.natCast_eq_zero_iff _ _).1 hj))⟩, rfl⟩, Finset.mul_sum]
  refine dead_sum_of_forall τ X fun a => ?_
  obtain ⟨k, nil⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›
  obtain ⟨Q, r, o⟩ := (Over.refl pt).step (base τ).stable nil (s a) fun w m _ _ => .inl (sp a w m)
  rw [← o.t] at t
  refine symbolVanishesAt_of_step τ X r o.pt (c.le.le.trans (c.le'.le.trans le)) t ?_ (mem a) (onto a) ax (test_step te (full τ) (s a) (mem a)) p fun U l hs u v =>
    ⟨f, te.mono o.le l, fun x a b c => nu_artin X.H.one X.H.two X.hA f1 hs a b c u v (te.mono le_rfl l)⟩
  obtain ⟨ad, co, un⟩ := V.mem_homs_padic.1 hom
  refine massSymbolsVanish_of_isDeep (S := V.above o.le) X hm hj res (locPt_mono o.pt c.le.le) t ((s a).isBase (base τ)).stable
    (FieldTowers₂.deep_above (fun w m => τ.Γ.ready.deep w (le (c.le'.le m))) _)
    ((V.above o.le).mem_homs_padic.2 ⟨fun g h => ad (Fld.res o.le g) (Fld.res o.le h), co.comp (Fld.res o.le).continuous, fun w m g => un w m (Fld.res o.le g)⟩)
    (onto a) (fun w m => (nonvanishingPlaces_eq_and_isStable hom o.le).1.ge (c.live (c.le'.le m))) (fun w m g d => FieldTowers₂.toZMod_eq_zero.1 ?_) fun w m => ?_
  · simpa [BaseChange₃.bar, c.van' w m ⟨g, o.le d.2⟩ d.1, a.2] using ((s a).ker ⟨g, o.le d.2⟩).1 d.2
  obtain ⟨g, d, u, y, z⟩ : ∃ g : F.G, ↑g ∈ w.D ∧ F.σ g ≠ 0 ∧ (P.x g).y = 1 ∧ γ g = 0 := by
    obtain ⟨v, b, rfl⟩ := FieldTowers₂.exists_place F w
    obtain ⟨g, d, u, y, z⟩ := thin v (by simpa only [inv_smul_smul] using! (isLevel_pPlaces F.G).stable _ (inv_mem b.2) _ m)
    obtain ⟨G₀, gal, -, ker⟩ := exists_kernel pt
    exact ⟨b * g * b⁻¹, Place.conj_mem_D_smul.2 d, (FieldTowers₂.IsAdd.conj S.σ_mem.1 b g).trans_ne u, (ker _).1 (gal.conj_mem _ b.2 _ ((ker g).2 y)),
      (FieldTowers₂.IsAdd.conj (f := fun g : F.G => γ g) ad b g).trans z⟩
  exact ⟨⟨g, sp a w (S.isLevel.pPlaces_subset m) ⟨d, g.2⟩⟩, d, by rwa [Fld.σ, (s a).dε_eq], by rwa [o.x], z⟩
end

theorem exists_onChain_unr_pull_eq [IsLocalRing R] (P : Th.ComplexesTheorems) {x : Pt O (S.Tor (n + 2)) R} (o : OnChain Th x) (le : S ≤ T) (hT : T.Large) (s : T.IsSeedPt (BaseChange₃.upSeed le x.centre)) :
    ∃ 𝒬 ∈ BaseChange₃.fresh F, ∀ V, T ≤ V → V.IsDeep → V.Large → (∀ w ∈ V, w ∉ T → w ∈ 𝒬) →
      ∃ x' : Pt O (V.Tor (n + 2)) R, OnChain Th x' ∧ V.Unr S x' ∧ x'.pull (S.toTor V _ le_rfl) = x := by
  have fr : ∀ᶠ w in BaseChange₃.fresh F, ∀ i k, i < k → ¬ T.Collides (T.ratios (BaseChange₃.upSeed le x.centre) i k) w := by
    simp only [Filter.eventually_all]; exact fun i k lt => (BaseChange₃.ratios_free hT.toFull s lt.ne).1.fresh
  refine ⟨_, fr, fun V l d hV q => ?_⟩
  have s' := (BaseChange₃.isSeedPt_up (P.hypU hT) (P.hypU hV) l s fun i k lt w a b => q w a b i k lt).1
  rw [BaseChange₃.upSeed_upSeed (P.hypU hT)] at s'
  obtain ⟨x', on, u, e, c, -⟩ := BaseChange₃.exists_raise P o.large hV (le.trans l) o.on s'
  obtain ⟨a, ha, -⟩ := BaseChange₃.exists_euler (le.trans l)
  refine ⟨x', ⟨on, d, hV, fun i k h => ?_⟩, u, e⟩
  rw [c, (BaseChange₃.ratios_upSeed (P.hypU o.large) (P.hypU hV) _).1, Ideal.mem_comap, ha]
  exact Ideal.mul_mem_left _ _ (o.chain i k h)

theorem agree (X : Ctx Th n m) (hm : 0 < m) (σ : Site Th n A S) {θ Ξ : S.BoundedMeasures σ.Γ.x.centre} (hθ : Th.IsKatz θ) (hΞ : IsSelmer Th Ξ) :
    AgreeMod S θ Ξ σ.Γ.x (σ.t ^ (m + 1)) := by
  have H := X.H
  have := (σ.domain_X H).2.1
  obtain ⟨Z, hZ, thin⟩ := σ.exists_thin
  suffices q : MassesSupportedOnKernel Z θ Ξ σ.Γ.x (σ.t ^ (m + 1)) by
    intro _ _ _ _ g
    exact MassesSupportedOnKernel.agree H.one H.two X.hA hθ hΞ (σ.onChain H).on (σ.minimal H) (Z := Z)
      (fun v w => ⟨(hZ v).1.trans (le_trans (by ring_nf; omega) ((base σ).deg_ge _ w)), (hZ v).2⟩) q g
  intro T γ V γ' c seed j hj f te z
  have le := c.le.le.trans c.le'.le
  have deep := (σ.Γ.ready.deep.of_deepLE c.le).of_deepLE c.le'
  have ax := axis_le c.axis c.le'.le fun _ m _ => c.live m
  obtain ⟨𝒬, q, up⟩ := exists_onChain_unr_pull_eq H.one (σ.onChain H) le c.large seed
  obtain ⟨W, l, new, D, ⟨τ⟩⟩ := exists_high σ X le deep _ (Filter.inter_mem q (ax.fresh c.large.toFull))
  obtain ⟨x, on, un, e⟩ := up W l τ.Γ.ready.deep τ.Γ.ready.large fun w a b => (new w a b).1
  have ax' := axis_le ax l fun w a b => (new w a b).2
  have te' : IsTestFn W f := te.mono le_rfl l
  rw [← mass_level H.one H.two X.hA (base σ).f1 hθ hΞ (deep.deepLE le) (on.deep.deepLE l) (σ.onChain H).on le_rfl ax ax' te,
    ← nu_eq H.one H.two X.hA (base σ).f1 hθ hΞ D.le on un e.symm (σ.onChain H).on le_rfl ax' te']
  obtain ⟨π, lo, pe, low⟩ := D.exists_lower_top H σ τ
  have o := X.ord τ γ j f ax' te'
  obtain ⟨⟨r, hr⟩, sy⟩ := low X.mode _ m (nuFam_ok_of_axis j τ X ax' te') o x on un e
  obtain ⟨s, hs, -⟩ := exists_sym j τ X ax' te'
  replace sy := (sym_iff σ).1 (sy s ((sym_iff τ).2 hs))
  rw [hr, σ.lead_eq H] at sy
  suffices k : π (p * s) ∈ σ.ideal 0 by
    obtain ⟨_, _⟩ := σ.domain_C
    have : σ.Γ.c (π s) = 0 := by simpa [NeZero.ne p] using (σ.dvd_c_iff 0).2 k
    rw [pow_succ]
    exact (mul_dvd_mul_left _ ((σ.j_eq_zero H).1 ((σ.Γ.isUnit.pow m).mul_left_eq_zero.1 (sy.trans this)))).trans hr.symm.dvd
  refine thin 0 (.inr rfl) _ fun w k wit => ?_
  generalize hI : σ.ideal 0 ⊔ σ.𝒜.P.thinIdeal w ⊔ maximalIdeal _ ^ k = I
  obtain rfl | ne := eq_or_ne I ⊤
  · trivial
  replace hI := hI.le
  simp only [sup_le_iff, GPt.thinIdeal, iSup_le_iff] at hI
  have := Ideal.Quotient.nontrivial_iff.2 ne
  have su := Ideal.Quotient.mk_surjective (I := I)
  have := IsLocalRing.of_surjective' _ su
  have loc := IsLocalHom.of_surjective _ su
  have : IsArtinianRing (σ.𝒜.A ⧸ I) := (isArtinianRing_iff_isNilpotent_maximalIdeal _).2
    ⟨k, by rw [← map_maximalIdeal_of_surjective _ su, ← Ideal.map_pow]; exact Ideal.map_mk_eq_bot_of_le hI.2⟩
  have u : σ.IsPoint 0 (Ideal.Quotient.mkₐ O I) := ⟨loc, Nat.cast_zero, Ideal.Quotient.eq_zero_iff_mem.2 (hI.1.1 (Ideal.subset_span (.inr rfl)))⟩
  have ad : FieldTowers₂.IsAdd fun g : F.G => γ g := (axis_iff.1 ax).1.1
  obtain ⟨-, s', hs', d⟩ := dead_p_mul_nu X hm hj (R := σ.𝒜.A ⧸ I)
    (residue_surjective.forall.2 <| su.forall.2 fun a => (σ.𝒜.res (residue _ a)).imp fun _ e => congrArg (ResidueField.map (Ideal.Quotient.mk I)) e)
    (σ.isLocPt.map (Ideal.Quotient.mk I)) u.t c l τ ax' te' z fun v hv => ⟨w v, (Subgroup.closure_le _).2 (hZ v).2 (wit v hv).1, (wit v hv).2,
      .trans (Matrix.ext fun i k => Ideal.Quotient.eq.2 (hI.1.2 v hv (Ideal.subset_span ⟨i, k, rfl⟩))) (Ideal.Quotient.mk I).mapMatrix.map_one,
      (Subgroup.closure_le ad.hom.ker).2 (c.kills v hv) (wit v hv).1⟩
  obtain ⟨a, b⟩ := point_comp σ τ lo pe u
  obtain ⟨_, _, k⟩ := Ideal.mem_span_pair.1 ((τ.dvd_c_iff 0 (s := p * s - s')).1 (by rw [map_sub, ← hs', ← lead_mul τ H o hs p]; simp))
  refine Ideal.Quotient.eq_zero_iff_mem.1 (show (Ideal.Quotient.mkₐ O I).comp π (p * s) = 0 from ?_)
  simp only [← eq_sub_iff_add_eq.1 k, map_add, map_mul, a.t, d _ a b, Nat.cast_zero, map_zero, zero_mul, mul_zero, add_zero]

theorem succ (X : Ctx Th n m) : NuOrd n Th (m + 1) := by
  intro F A S σ γ j f ax te
  have o := σ.onChain X.H
  have f1 := (base σ).f1
  have := (σ.domain_X X.H).2.1
  obtain ⟨θ, Ξ, a, b⟩ := exists_pair X.H X.hA f1 o
  refine (AgreeMod.dvd_mass (j := j) a.reduces (o.deep.deepLE le_rfl) (o.on.near.over le_rfl) ax b.reduces ?_ te).trans
    (nu_self X.H X.hA f1 o le_rfl a b ax te).symm.dvd
  obtain rfl | hm := m.eq_zero_or_pos
  · exact agree_eis X.H.one X.H.two X.hA (X.H.ih f1 o.deep o.large n le_rfl) a b o.on (by rw [σ.map_IU_last_eq_span_t X.H, zero_add, pow_one])
  · exact agree X hm σ a b

end ArtinAllFields.EisensteinLadder.MassSymbols
