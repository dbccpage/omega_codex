import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.PurePointRing
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.OrdinaryResolution
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Ex.ExchangeJoin
open CategoryTheory IsLocalRing Gal Function
open Pat (OO ultraLimitHom StageIndex₂)
open ArtinSoluble.CA (IsCNL)
variable {p : ℕ} [Fact p.Prime] {W A B B' H K : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {S : D.K.Lev}
  [CommRing A] [CommRing B] [CommRing B'] [CommRing H] [Field K]
  {𝔱 : ComplexChoices W D} {𝒜 : D.Cls} {b' : ℕ}
  {Z : Set ((𝔱.fr n S).Ops 𝔱.𝔫)} {𝔶 : Ideal (𝒰 (OO W) D.K n)} {N 𝔮 : Ideal (𝕋 (OO W) D.K n)} {σ : CharacterOrdering D n}

variable (b 𝔱 𝒜 b' Z 𝔶 𝔮 σ) in
structure Leg : Prop extends IsPt b (𝔱.fr n S) Z 𝒜 𝔶 𝔮 σ where
  eq : σ.blk b = blk D b'
  hb : b' + 2 * D.b ≤ n
  line : (𝔱.fr n S).IsLine 𝔱.𝔫 (hecke ((blk D b').locus 𝔶 S))
  notBad : ∃ 𝔭, 𝔮 = hecke 𝔭 ∧ 𝔭.IsPrime ∧ (blk D b').locus 𝔶 S ≤ 𝔭 ∧ 𝔱.NotBad n b' S Z 𝔶 𝔭

variable [IsCNL B] {𝒯 : List ((𝔱.fr n S).Tower 𝔱.𝔫)} {ρ : OO (𝔱.fr n S).Λ →+* B} {π : B →+* H} {g : 𝕋 (OO W) D.K n →+* H} {θ : (𝔱.fr n S).Ops 𝔱.𝔫 → B}
  {e : (𝔱.fr n S).Ops 𝔱.𝔫 →₀ B} (s : Site (𝔱.fr n S) Z 𝔶 N 𝔮 𝒯 ρ π g θ e) (h : Leg b 𝔱 𝒜 b' Z 𝔶 𝔮 σ) (ag : Agrees (𝔱.fr n S) Z 𝔶 π g θ)
include h

theorem Leg.le : sheet S 𝔶 ≤ hecke ((blk D b').locus 𝔶 S) := h.eq ▸ h.sheet_le

theorem Leg.theta : (𝔱.fr n S).HasTheta Z (hecke ((blk D b').locus 𝔶 S)) := by
  have a := at_blk h.U σ b
  rw [h.eq] at a
  exact ⟨h.th.deep, h.th.letter, h.line, _, (h.U.nice a.1).prime, h.nice.ge.trans a.2, rfl⟩

include s ag

theorem Site.absent {κ : B →+* K} (k : RingHom.ker κ = maximalIdeal B) : ((𝔱.fr n S).cxR (𝔱.comp n b' S) (κ.comp ρ)).Absent ((𝔱.fr n S).monos Z) (κ ∘ θ) := by
  obtain ⟨x, rfl⟩ := fac s.nb.surj ((ker_le s.nb).trans k.ge)
  obtain ⟨𝔭, rfl, q, l, T, m, ⟨a, na, c, -, t⟩, z⟩ := h.notBad
  obtain ⟨y, sp, ex⟩ := h.th.expand m
  have kg := ker_centre s.nb k
  obtain ⟨a', c', t', u, v⟩ := h.th.mono h.line h.le m ((ex K).2 (x.comp g) (x.comp π ∘ θ) (ag K x k))
  rw [show (x.comp π).comp ρ = (x.comp g).comp (𝔱.fr n S).ι from RingHom.ext fun a => congrArg x (s.nb.comm a).symm]
  refine ⟨emap ((x.comp g).comp (𝔱.fr n S).ι) y, ⟨fun T m => sp T (Finsupp.support_mapRange m), .mk0 _ fun z => ?_⟩, fun j => ?_⟩
  · rw [z, mul_zero] at v
    exact q.mul_notMem na (fun m => u.ne_zero (kg.ge m)) ((Submodule.sub_mem_iff_left _ (𝔭.mul_mem_right c (kg.le v.symm))).1 (l (t _ _ t')))
  · obtain ⟨φ, eq⟩ := exists_gen kg
    rw [(ex K).1, ← eq, RingHom.comp_assoc]
    refine homologyMap_op_eq_zero_of_eqv ((𝔱.fr n S).cxR_baseChange _ _ φ) (homology_tens ?_ _)
    rw [Frame.cxR_eq]; exact z j

theorem Site.crit (m₁ : 𝔱.crit n b' S ∈ 𝒯) (m₂ : 𝔱.comp n b' S ∈ 𝒯) [IsLocalRing B'] {f : B →+* B'} (su : Surjective f)
    (ker : RingHom.ker f = ((𝔱.fr n S).weightIdeal₂ (blk D b')).map ρ) : letI 𝔣 := 𝔱.fr n S; letI J := hecke ((blk D b').locus 𝔶 S)
    ∃ (I : _) (val : _ → B), (𝔣.cxR (𝔱.crit n b' S) (f.comp ρ)).Resolves (emap f e) (Sh.top (n + 1) 𝔱.𝔫.K) I (f ∘ val) ∧
      I ⊔ .span {f (ρ 𝔣.wInLimitRing)} = (germ π g J).map f ∧ (∀ x, f (ρ 𝔣.wInLimitRing) * x ∈ I → x ∈ I) ∧
      ∀ (R : Type) [CommRing R] (x : H →+* R), J ≤ RingHom.ker (x.comp g) → (∀ T ∈ 𝔣.polys Z, 𝔣.ThVal J (x.comp g) T (x.comp π (val T))) ∧
        letI X := 𝔣.cxR (𝔣.ord 𝔱.𝔫) ((x.comp π).comp ρ)
        ∃ c : Vec X.X (Sh.top (n + 1) 𝔱.𝔫.K), c.IsProj (X.act (emap (x.comp π) e)) ∧ ∀ T, c.val (X.op T) = x.comp π (val T) := by
  have lg := s.le_germ h.1
  obtain ⟨B₂, _, _, f', s', k'⟩ := exists_quot (lg.trans (s.germ_le h.1))
  obtain ⟨val₀, lf, r⟩ := s.ord h.1 ag s' k'
  obtain ⟨-, m, t, ind, sp⟩ := s.weights h.1
  rw [h.eq] at lg k' r sp
  obtain ⟨f₂, rfl⟩ := fac su (ker.trans_le (le_sup_right.trans k'.ge))
  have := isNoetherianRing_of_surjective _ _ f su
  have := s.reg
  have : IsRegularLocalRing (B ⧸ (⊥ : Ideal B)) := .of_ringEquiv (RingEquiv.quotientBot B).symm
  have kt := (ker.trans sp).trans (bot_sup_eq _).symm
  have := regular_of su kt (ind.anti bot_le).regular
  have := RegularLocalRings.isDomain B'
  have w : f (ρ (𝔱.fr n S).wInLimitRing) ≠ 0 := fun z => (ind.anti (J' := ⊥ ⊔ .span {ρ (𝔱.fr n S).wInLimitRing}) (le_sup_of_le_left (sup_le bot_le
    ((Ideal.span_singleton_le_iff_mem _).2 (mem_germ s.nb ((𝔱.fr n S).iota_wR ▸ h.th.w_mem)))))).notMem (by rw [bot_sup_eq]; exact s.w) (Ideal.mem_sup_left (kt.le z))
  obtain ⟨P, -⟩ := ((s.prim₁ (.tail _ m₁)).bc su).eqv (Frame.cxR_baseChange ..)
  have ab := s.absent h ag (ker_eq_maximalIdeal ((residue B₂).comp (f₂.comp f)) (residue_surjective.comp s'))
  rw [RingHom.comp_assoc] at ab
  have ev := (𝔱.fr n S).cxR_baseChange (𝔱.crit n b' S) (f.comp ρ) f₂
  rw [← RingHom.comp_assoc] at ev
  have r₂ := r
  rw [← extendedMap_comp] at r₂
  obtain ⟨I, val, res, sup, reg, v⟩ := OrdinaryComplexParts.Resolves.lift (f := f₂) (e := emap f e) r₂ P
    ((𝔱.fr n S).isFin_cxR h.th.deep (𝔱.isFin h.th.deep h.hb _ (.tail _ (.head _))).choose_spec _ (map_natCast f p ▸ s.up.map f)).bd (mul_right_injective₀ w)
    (Surjective.of_comp (g := f) s') (by rw [ker_fac su, k', Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker _).2 ker.ge, sup_bot_eq, map_single])
    ((𝔱.cxR_triangle h.th.deep h.hb (ρ := (f₂.comp f).comp ρ) (map_natCast (f₂.comp f) p ▸ s.up.map _) (fun r m => k'.ge (Ideal.mem_sup_right (Ideal.mem_map_of_mem ρ m)))
      (k'.ge (Ideal.mem_sup_left (Ideal.subset_span rfl)))).congr .refl ev.symm .refl)
    (by rw [extendedMap_comp]; exact (((s.prim₁ (.tail _ m₂)).bc s').eqv (Frame.cxR_baseChange ..)).null residue_surjective (ab.eqv (Frame.cxR_baseChange ..).symm))
  obtain ⟨val, rfl⟩ := su.comp_left val
  have cm := (Ideal.comap_map_of_surjective' _ s' _).trans (sup_of_le_left (k'.trans_le lg))
  refine ⟨I, val, res, sup.trans ((Ideal.map_comap_of_surjective f su _).symm.trans (congrArg _ cm)), reg, fun R _ x l => ?_⟩
  have gk := germ_ker (π := π) l
  have eq (T) : x.comp π (val T) = x.comp π (val₀ T) := (RingHom.sub_mem_ker_iff _).1 (gk (cm.le (by rw [Ideal.mem_comap, map_sub]; exact v T)))
  simp only [eq]
  refine ⟨fun T m => h.th.mono h.line h.le m (lf R x (h.le.trans l) T m), ?_⟩
  generalize x.comp π = y at gk
  obtain ⟨y, rfl⟩ := fac s' ((k'.trans_le lg).trans gk)
  rw [RingHom.comp_assoc, ← extendedMap_comp]
  exact r.vec (Ideal.map_le_iff_le_comap.2 gk) (Frame.cxR_baseChange ..)

end ArtinAllFields.EF.RankInduction₂.Ex.ExchangeJoin
