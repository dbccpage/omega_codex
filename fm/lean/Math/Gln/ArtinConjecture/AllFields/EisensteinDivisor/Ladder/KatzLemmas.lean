import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.NuInvariant
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.WeierstrassPolynomials
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Axis
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SelmerDeterminant
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Raising
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.InitialPoints
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Local
noncomputable section
namespace ArtinAllFields.EisensteinLadder.KatzLemmas
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R R' : Type} [CommRing O] [IsCoef p O] [CommRing R] [CommRing R']
  {n : ℕ} {S T V : F.Lev} {Th : Theory E O} {𝔰 𝔱 : Ideal (S.𝔸 O (n + 1))} {θ Ξ : S.BoundedMeasures 𝔰} {γ : 𝔾 p → ℤ_[p]} {j : ℕ} {f : 𝔾 p → ℤ}
  {x : Pt O (S.Tor (n + 1)) R}
variable [IsLocalRing R] [IsLocalRing R'] {z : Sd F O n}

theorem onChain (h : IsChainPt 𝔰) (o : Th.IsPointOfSheet x) (le : x.centre ≤ 𝔰) : OnChain Th x := ⟨o, h.deep, h.large, (h.of_le o.near.seed le).chain⟩

theorem regular (a : z.IsAt S) {w} (h : ∀ i j, i ≠ j → ¬ S.Collides (S.ratios (z.pt S) i j) w) : w ∈ z.regular :=
  Sds.exists_injective z (w.D.subgroupOf F.G) fun i j e => by_contra fun ne => h i j ne <| by rwa [Sds.ratios_pt a.large.toFull a.has, Sds.collides_sp_iff a.has]

theorem infOrder [NeZero n] (a : z.IsAt S) (b : z.IsAt T) : S.InfOrder S T := fun w m _ => by
  obtain ⟨g, d, inj⟩ := b.subset m
  refine ⟨g, d, fun o => NeZero.ne n (congrArg Fin.val (inj (a₁ := Fin.last n) (a₂ := 0) ?_))⟩
  obtain ⟨k, pos, e⟩ := o.exists_pow_eq_one
  refine div_eq_one.1 (show (z.χ (Fin.last n) / z.χ 0) g = 1 from Units.ext (Sds.eq_one_of_pow (Sds.div_one_mem z _ _ g) pos.ne' ?_))
  rw [← map_pow] at e
  rw [← Units.val_pow_eq_pow_val, ← map_pow, Sds.has_div a.has _ _ (g ^ k) ((QuotientGroup.eq_one_iff _).1 e)]; rfl

theorem bar_mem {η} (h : η ∈ S.homs ℤ_[p]) : BaseChange₃.bar η ∈ S.homs (ZMod p) := ⟨fun _ _ => by simp [BaseChange₃.bar, h.1], fun g m => by simp [BaseChange₃.bar, h.2 g m]⟩

theorem onto {η ψ} (h : η ∈ S.homs ℤ_[p]) (k : ψ ∈ T.homs (ZMod p)) {g} (one : η g = 1) (ne : ψ ≠ ψ g • BaseChange₃.bar η) : 1 ∈ η '' {g | ψ g = 0} := by
  have pow {A : Type} [CommRing A] {S : F.Lev} {η} (h : η ∈ S.homs A) (g) (n : ℕ) : η (g ^ n) = n * η g := by
    obtain ⟨f, e⟩ := S.mem_homs_iff.1 h; simp [e]
  obtain ⟨a, ne⟩ := Function.ne_iff.1 ne
  obtain ⟨b, z, u⟩ : ∃ b, ψ b = 0 ∧ η b ∉ RingHom.ker PadicInt.toZMod := ⟨a ^ (ψ g).val * g ^ (-ψ a).val, by simp [k.1, pow k, mul_comm], by
    rw [RingHom.mem_ker, h.1, pow h, pow h, one]
    simp only [map_add, map_mul, map_natCast, ZMod.natCast_zmod_val, mul_one, add_neg_eq_zero]; exact ne.symm⟩
  rw [PadicInt.ker_toZMod] at u
  obtain ⟨t, e⟩ := (notMem_maximalIdeal.1 u).exists_left_inv
  rw [← e]
  refine PadicInt.denseRange_natCast.induction_on t ?_ fun n => ⟨b ^ n, by simp [pow k, z], pow h _ _⟩
  exact ((isClosed_eq (T.mem_homs_zmod.1 k).2.1 continuous_const).isCompact.image (S.mem_homs_padic.1 h).2.1).isClosed.preimage (continuous_mul_const _)

variable (Th x) in
structure Univ : Prop where
  sheet : IsSheet Th x
  lift : ∀ {R' : Type} [CommRing R'] [IsLocalRing R'] {y : Pt O (S.Tor (n + 1)) R'}, Th.IsPointOfSheet y → y.centre ≤ x.centre →
    ∃ g, y = x.map g ∧ (IsSheet Th y → Function.Injective g)

variable (P : Th.ComplexesTheorems)
include P

theorem exists_univ (h : IsChainPt 𝔰) : ∃ (X : Type) (_ : CommRing X) (_ : IsLocalRing X) (x : Pt O (S.Tor (n + 1)) X), Univ Th x ∧ x.centre = 𝔰 := by
  obtain ⟨X, _, _, x, s, rfl, -, l⟩ := h.exists_sheet P
  refine ⟨X, _, _, x, ⟨s, fun o le => (l _ _ o le).imp fun g k => ⟨k.1, fun t => (injective_iff_map_eq_zero _).2 fun a z => ?_⟩⟩, rfl⟩
  refine (s.spec P h.large).1.near.complete.haus' a fun m => ?_
  simp [SModEq.zero, ← k.2 t m, z]

variable (P₂ : Th.BaseChangeTheorems) (hA : PartA Th n)
include P₂ hA

theorem exists_both (h : IsChainPt 𝔰) : ∃ θ Ξ : S.BoundedMeasures 𝔰, Th.IsKatz θ ∧ IsSelmer Th Ξ :=
  exists_and_exists_comm.1 ⟨(P.atLevel h.large n).exists_katz _ h.seed, exists_selmer P (hA.carries P h.f1 h.deep h.large) h⟩

theorem nu_self (hθ : Th.IsKatz θ) (hΞ : IsSelmer Th Ξ) (o : Th.IsPointOfSheet x) (le : x.centre ≤ 𝔰) (hγ : Axis S γ) (hf : IsTestFn S f) :
    nu Th γ j f x = mass S γ j f θ x - mass S γ j f Ξ x :=
  nu_eq P P₂ hA hΞ.seed.f1 hθ hΞ le_rfl (onChain hΞ.seed o le) (fun w m _ _ _ => by simp [S.loc_of_not_mem m])
    (by rw [toTor, S.levelNormHom_self]; exact x.pull_id.symm) o le hγ hf

theorem nu_map (c : IsChainPt x.centre) (o : Th.IsPointOfSheet x) {g : R →+* R'} (o' : Th.IsPointOfSheet (x.map g)) (hγ : Axis S γ) (hf : IsTestFn S f) :
    nu Th γ j f (x.map g) = g (nu Th γ j f x) := by
  obtain ⟨θ, Ξ, hθ, hΞ⟩ := exists_both P P₂ hA c
  have m {θ : S.BoundedMeasures x.centre} (r : Reduces θ) := mass_map (j := j) r (.refl S) (o.near.over le_rfl) hγ hf g (o'.near.over (x.centre_map_le g))
  rw [nu_self P P₂ hA hθ hΞ o le_rfl hγ hf, nu_self P P₂ hA hθ hΞ o' (x.centre_map_le g) hγ hf, m hθ.reduces, m hΞ.reduces, map_sub]

theorem near (h : IsChainPt 𝔰) (k : IsChainPt 𝔱) (le : 𝔱 ≤ 𝔰) (H : KatzAt Th 𝔱) : KatzAt Th 𝔰 := fun w o l γ j f hγ hf => by
  obtain ⟨X, _, _, x, u, rfl⟩ := exists_univ P h
  obtain ⟨Y, _, _, y, s, rfl, -⟩ := k.exists_sheet P
  have ox := (u.sheet.spec P h.large).1
  have oy := (s.spec P h.large).1
  obtain ⟨g, rfl, inj⟩ := u.lift oy le
  obtain ⟨g', rfl, -⟩ := u.lift o l
  rw [nu_map P P₂ hA h ox o hγ hf, (map_eq_zero_iff g (inj s)).1 ((nu_map P P₂ hA h ox oy hγ hf).symm.trans (H _ oy le_rfl γ j f hγ hf)), map_zero]

theorem of_agree (u : Univ Th x) {θ Ξ : S.BoundedMeasures x.centre} (hθ : Th.IsKatz θ) (hΞ : IsSelmer Th Ξ) (H : AgreeMod S θ Ξ x 0) : KatzAt Th x.centre := fun y o l γ j f hγ hf => by
  obtain ⟨ox, _, -⟩ := u.sheet.spec P hΞ.seed.large
  obtain ⟨g, rfl, -⟩ := u.lift o l
  rw [nu_map P P₂ hA hΞ.seed ox o hγ hf, nu_self P P₂ hA hθ hΞ ox le_rfl hγ hf,
    zero_dvd_iff.1 (AgreeMod.dvd_mass hθ.reduces (.refl S) (ox.near.over le_rfl) hγ hΞ.reduces H hf), map_zero]

theorem agree (u : Univ Th x) {θ Ξ : S.BoundedMeasures x.centre} (hθ : Th.IsKatz θ) (hΞ : IsSelmer Th Ξ) (a : z.IsAt S) (b : z.IsAt V) (c : z.pt S ≤ x.centre)
    (le : S.DeepLE T) (le' : T ≤ V) (hγ : Axis T γ) (hγ' : Axis V γ) (H : KatzAt Th (z.pt V)) : AgreeMod T θ Ξ x 0 := by
  obtain ⟨ox, _, _, pr, -⟩ := u.sheet.spec P a.large
  have : CharZero R := by
    obtain ⟨q, k⟩ := CharP.exists R
    obtain h | rfl := CharP.char_is_prime_or_zero R q
    · exact (pr.not_unit ((CharP.isUnit_natCast_iff h).2 fun d => pr.ne_zero ((CharP.cast_eq_zero_iff R q p).2 d))).elim
    · exact CharP.charP_to_charZero R
  intro R' _ _ _ g' y'
  refine agree_of_mass hθ.reduces le (ox.near.over le_rfl) hγ hΞ.reduces (fun j f hf => ?_) g' y'
  obtain ⟨Y, _, _, y, s, e, -⟩ := a.toIsChainPt.exists_sheet P
  have oy := (s.spec P a.large).1
  rw [← e] at c
  obtain ⟨g, rfl, inj⟩ := u.lift oy c
  obtain ⟨y, o, ce, un, eq, -⟩ := exists_raise P P₂.levels (le.le.trans le') a b oy e
  have m {θ : S.BoundedMeasures x.centre} (r : Reduces θ) := mass_map (j := j) r le (ox.near.over le_rfl) hγ hf g (oy.near.over c)
  apply inj s
  rw [← m hθ.reduces, ← m hΞ.reduces, ← sub_eq_zero, ← mass_level P P₂ hA a.f1 hθ hΞ le (b.deep.deepLE le') oy c hγ hγ' hf,
    ← nu_eq P P₂ hA a.f1 hθ hΞ (le.le.trans le') (onChain b.1 o ce.le) un eq oy c hγ' (hf.mono le_rfl le')]
  exact H y o ce.le γ j f hγ' (hf.mono le_rfl le')

theorem level [NeZero n] (le : S ≤ T) (a : z.IsAt S) (b : z.IsAt T) (H : KatzAt Th (z.pt T)) : KatzAt Th (z.pt S) := by
  obtain ⟨X, _, _, x, u, e⟩ := exists_univ P a.1
  obtain ⟨θ, Ξ, hθ, hΞ⟩ := exists_both (𝔰 := x.centre) P P₂ hA (e ▸ a.1)
  obtain ⟨γ, h, k⟩ := exists_axis a.large le (infOrder a b)
  rw [← e]
  exact of_agree P P₂ hA u hθ hΞ (agree P P₂ hA u hθ hΞ a b e.ge (.refl S) le h k H)

theorem katzXi (h : ∀ {S : F.Lev} {𝔰 : Ideal (S.𝔸 O (n + 1))}, IsChainPt 𝔰 → KatzAt Th 𝔰) (hF : F.F1) (hd : S.IsDeep)
    (hS : S.Large) (le : S.DeepLE T) (hi : S.InfOrder S T) : Th.KatzXi S n T := by
  intro 𝔰 θ hθ A _ _ R _ _ _ _ y Q o l ch co tr fl ab ρ hρ
  have c : IsChainPt 𝔰 := ⟨hF, hd, hS, hθ.seed, fun i j e => l (ch i j e)⟩
  obtain ⟨X, _, _, x, u, rfl⟩ := exists_univ P c
  obtain ⟨-, Ξ, -, hΞ⟩ := exists_both P P₂ hA c
  obtain ⟨𝔱, lt, gen⟩ := BaseChange₃.exists_general c.seed
  obtain ⟨z, a, rfl, -⟩ := (c.of_le gen.1 lt).exists_sd
  obtain ⟨γ, ax, ax'⟩ := exists_axis hS le.le hi
  obtain ⟨V, le', new, L⟩ := BaseChange₃.exists_level_large T hS.witness hS.witnessBar _ (Filter.inter_mem a.fresh (Filter.inter_mem (ax.fresh hS.toFull) BaseChange₃.fresh_deep))
  have b := a.mono (le.trans ⟨le', fun w m k => (new w m k).2.2.1⟩) L fun w m k => (em (w ∈ T)).elim
    (fun t => regular a fun _ _ ne => BaseChange₃.general_spares (P.hypU hS) gen (hi w t k) (BaseChange₃.ratios_mem_quots ne)) fun t => (new w m t).1
  obtain ⟨g, e, -⟩ := u.lift o l
  have k := agree P P₂ hA u hθ hΞ a b lt le le' ax' ((axis_iff_of_le (axis_iff.1 ax').1 le' fun w m k => (new w m k).2.1).2 ax') (h b.1) g y g.map_zero e (o.near.over l) tr
  rw [← hΞ.spec T le A y Q o l co fl ab ρ hρ]
  ext; simp only [Ideal.mem_span_singleton, k.dvd_iff_dvd_left]

set_option maxHeartbeats 600000 in
theorem quiet {η : F.Prime → 𝔾 p → ZMod p} (a : z.IsAt S) (hη : ∀ v ∈ S.primes, IsLocClass F v.place (η v))
    (H : ∀ {F' : Fld E} (T : F.Lev) (T' : F'.Lev) (ψ) (h : z.GoodStep S η T T' ψ), KatzAt Th ((z.res h.has.step.le).pt T'))
    (s : IsSheet Th x) (e : x.centre = z.pt S) {θ Ξ : S.BoundedMeasures x.centre} (hθ : Th.IsKatz θ) (hΞ : IsSelmer Th Ξ) {Z γ'} (cr : IsCross S T γ Z V γ')
    (reg : T.set ⊆ z.regular) (hf : IsTestFn T f) (sup : ∀ g : F.G, BaseChange₃.bar γ' g = 0 → f g = 0) : 0 ∣ mass T γ j f θ x - mass T γ j f Ξ x := by
  obtain ⟨ox, _, _, pr, -⟩ := s.spec P a.large
  have le := cr.le.trans cr.le'
  obtain ⟨hom, ⟨g₁, mem, one⟩, -⟩ := axis_iff.1 cr.axis
  let Ok (U : F.Lev) := T ≤ U ∧ U.IsDeep ∧ U.set ⊆ nonvanishingPlaces γ F
  have ax {U} (o : Ok U) : Axis U γ := (axis_iff_of_le hom (cr.le'.le.trans o.1) fun _ m _ => o.2.2 m).2 cr.axis
  have oT : Ok T := ⟨le_rfl, a.deep.of_deepLE le, cr.live⟩
  obtain ⟨ψ, -, ex⟩ := a.exists_goodStep hη S le reg ((ax oT).fresh cr.large.toFull)
  replace ex := fun b c : ZMod p => ex (b • BaseChange₃.bar γ' - c • BaseChange₃.bar fun g => γ g)
    (sub_mem (Submodule.smul_mem _ _ (bar_mem cr.hom)) (Submodule.smul_mem _ _ (V.homs_mono cr.le'.le (bar_mem hom)))) fun w m g d => by
      obtain ⟨t, e⟩ := cr.van w m g ⟨d, g.2⟩
      simp [BaseChange₃.bar, e, cr.van' w (cr.le.le m) g d]
  have key (b : ZMod p) : ∃ U f', Ok U ∧ IsTestFn U f' ∧ (∀ g : F.G, f' g = if ψ g + b * BaseChange₃.bar γ' g = 0 then f g else 0) ∧
      mass U γ j f' θ x - mass U γ j f' Ξ x = 0 := by
    obtain ⟨F', U, U', l, new, g⟩ := ex b 0
    rw [zero_smul, sub_zero] at g
    have st := g.has.step
    have ok : Ok U := ⟨l, g.has.deep, fun w m => (em (w ∈ T)).elim (cr.live ·) (new w m)⟩
    have ind (f : 𝔾 p → ℤ) (h : F.G) : Set.indicator F'.G f h = if (ψ + b • BaseChange₃.bar γ') h = 0 then f h else 0 := by
      classical simp only [Set.indicator_apply, SetLike.mem_coe, st.ker]
    obtain ⟨φ, mφ, eφ⟩ := (BaseChange₃.step_lift g.has.large.toFull st g.has.mem).1
    have tU : IsTestFn U f := hf.mono le_rfl l
    have t : IsTestFn U (Set.indicator F'.G f) := by
      convert (isTestFn_of_hom (f := Set.indicator F'.G 1) mφ (if · = 0 then 1 else 0) fun h => by rw [ind, eφ]; rfl).mul tU using 1
      ext h; simp only [Pi.mul_apply, Set.indicator]; split_ifs <;> simp
    have ax' : Axis U' γ := by
      rw [show U' = U.above st.le from SetLike.coe_injective g.has.set_eq.symm]
      obtain ⟨h, k, o⟩ := onto hom g.has.mem (g := ⟨g₁, mem⟩) one fun k => by
        obtain ⟨_, _, _, -, -, g⟩ := ex b ((ψ + b • BaseChange₃.bar γ') ⟨g₁, mem⟩)
        exact g.fresh (by rw [← add_sub_assoc, ← k, sub_self]; exact zero_mem _)
      exact (ax ok).step st g.has.mem ⟨h, (st.ker h).2 k, o⟩
    obtain ⟨y, o, ce, un, eq, -⟩ := exists_raise P P₂.levels g.le a g.below ox e
    have oc := onChain g.below.1 o ce.le
    have tr : U.IsTransverse (U.ratios y.centre) (ψ + b • BaseChange₃.bar γ') := ce ▸ g.transverse
    have ce' : (y.pull (U'.toTor U _ st.le)).centre = (z.res st.le).pt U' := by rw [Pt.centre_pull, ce, Sd.pt_res g.below.has st.le g.has.set_eq]
    have o' := (P₂.baseChange g.has y o tr _ rfl (ce' ▸ g.above.seed)).1
    refine ⟨U, _, ok, t, ind f, (mul_eq_zero_iff_left pr.ne_zero).1 ?_⟩
    rw [← nu_eq P P₂ hA a.f1 hθ hΞ g.le oc un eq ox le_rfl (ax ok) t, ← nu_artin P P₂ hA a.f1 g.has oc tr (onChain g.above.1 o' ce'.le) (ax ok) ax' tU]
    exact H _ _ _ g _ o' ce'.le γ j f ax' (tU.mono st.le g.has.set_eq.le)
  choose U f' ok t val zero using key
  obtain ⟨B, oB, l⟩ : ∃ B, Ok B ∧ ∀ b, U b ≤ B := ⟨_, Finset.sup'_induction Finset.univ_nonempty U (p := Ok)
    (fun _ a _ b => ⟨le_sup_of_le_left a.1, fun w m => Or.elim m (a.2.1 w) (b.2.1 w), Set.union_subset a.2.2 b.2.2⟩) fun b _ => ok b, fun b => Finset.le_sup' U (Finset.mem_univ b)⟩
  have lv {U f} (o : Ok U) (l : U ≤ B) := mass_level (j := j) (f := f) P P₂ hA a.f1 hθ hΞ (o.2.1.deepLE (le.le.trans o.1)) (oB.2.1.deepLE l) ox le_rfl (ax o) (ax oB)
  have part (g : F.G) : f g = ∑ b, f' b g := by
    by_cases k : BaseChange₃.bar γ' g = 0
    · simp [val, sup g k]
    · simp [val, add_eq_zero_iff_eq_neg', ← eq_div_iff k]
  have sum {θ : S.BoundedMeasures x.centre} (r : Reduces θ) := mass_sum (j := j) r (oB.2.1.deepLE (le.le.trans oB.1)) (ox.near.over le_rfl) (ax oB) Finset.univ
    (hf.mono le_rfl oB.1) (fun b _ => (t b).mono le_rfl (l b)) fun g m _ => part ⟨g, m⟩
  rw [zero_dvd_iff, ← lv oT oB.1 hf, sum hθ.reduces, sum hΞ.reduces, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun b _ => (lv (ok b) (l b) (t b)).trans (zero b)

end ArtinAllFields.EisensteinLadder.KatzLemmas
