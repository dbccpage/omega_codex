import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.DistinguishedPolynomials.Equality
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.DistinguishedPolynomials.ConjugatePoint
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.AllTwists.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.UnitsStep
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.DistinguishedPolynomialComparison.ConjugationInvariance₂
open ArtinSoluble ArtinAllFields
open Gal Iwasawa IsLocalRing ArtinAllFields.EisensteinLadder ArtinAllFields.Fld.Lev Polynomial
variable {p : ℕ} [hpr : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {n : ℕ} {S : F.Lev} {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ Ξ : S.BoundedMeasures 𝔰}
  {γ : 𝔾 p → ℤ_[p]} {j : ℕ} {f : 𝔾 p → ℤ} {x : Pt O (S.Tor (n + 1)) R} {s : 𝔾 p}

theorem selmer_conj (C : S.ConjBy S s) (P : Th.ComplexesTheorems) (hC : Th.Carries S n) (hΞ : IsSelmer Th Ξ) [IsLocalRing R] [IsArtinianRing R]
    (y : Pt O (S.Tor (n + 1) × S.LevelClassGroup) R) (on : Th.IsPointOfSheet y.fst) (hc : y.fst.centre = 𝔰) (inv : y.fst.pull (torMap (n + 1) C.onH) = y.fst) :
    Associated (Ξ.val S (y.pull ((torMap (n + 1) C.onH).prodMap C.onCl))) (Ξ.val S y) := by
  subst hc
  have dS : S.DeepLE S := ⟨le_rfl, fun w a b => (b a).elim⟩
  have : CA.IsCNL R := {}
  have ch := hΞ.seed.chain
  choose a a0 a1 using on.near.seed.exists_isT hΞ.seed.large
  obtain ⟨Q₀, ab, -, -, fl⟩ := hC _ on ch (fun j => a j.succ) fun j => ⟨a0 _, (a1 _).2 _ Fin.castSucc_lt_succ (ch _ _ rfl)⟩
  obtain ⟨k, nil⟩ := AllTwists.exists_nil on.near.seed
  let _ := y.toAlgebra
  let _ := y.fst.toAlgebra
  have : CA.IsCNL (Iwasawa O (S.Tor (n + 1) × S.LevelClassGroup)) := {}
  replace fl : Gal.IsFlagged S (S.𝔸 O (n + 1)) Q₀ := fl (.id R) k nil
  replace fl : Gal.IsFlagged S (Iwasawa O (S.Tor (n + 1) × S.LevelClassGroup)) Q₀ :=
    fl.map _ (AllTwists.jacobson_le (O := O) (.inl (S.Tor (n + 1)) S.LevelClassGroup)) (.id R) fun _ => rfl
  obtain ⟨Q, et, ex, fl', ab'⟩ := exists_conjPt C (P.hypU hΞ.seed.large) on.near.seed inv fl ab
  let π := (torMap (n + 1) C.onH).prodMap C.onCl
  have e1 : (y.pull π).fst = y.fst := by rw [BaseChange₃.UniversalTwistPairs.fst_pull, inv]
  have co : y.ContOver (Iwasawa O (S.Tor (n + 1) × S.LevelClassGroup)) :=
    ⟨.id _, inferInstance, fun μ => by simp [RingHom.algebraMap_toAlgebra]⟩
  have co' : (y.pull π).ContOver (Iwasawa O (S.Tor (n + 1) × S.LevelClassGroup)) :=
    ⟨(push O π).toRingHom, ⟨fun a h => (isLocalHom_push (A := O) π).map_nonunit a h⟩, fun μ => by simp [RingHom.algebraMap_toAlgebra, Pt.pull_apply]⟩
  let ρ : MatRep F.G (Fin (n + 1)) R := MatRep.twist ⟨⟨Q₀.mat, by rw [Gal.GPt.mat, fl.one]; exact Gal.toMat_one ..⟩, fun g h => by
    simp only [Gal.GPt.mat, fl.mul]; exact Gal.toMat_orderMul ..⟩ (y.snd.chr.comp S.toCl.toMonoidHom)
  let ρ' : MatRep F.G (Fin (n + 1)) R := ρ.conj s fun a => (C.fld a).2
  have sel : ρ'.selmerDetIdeal (Iwasawa O (S.Tor (n + 1) × S.LevelClassGroup)) S.set (S.set \ E.P) =
      ρ.selmerDetIdeal (Iwasawa O (S.Tor (n + 1) × S.LevelClassGroup)) S.set (S.set \ E.P) :=
    Selmer.selIdeal_conj ρ s C.fld (S' := S.set) (Z' := S.set \ E.P) C.lev
      fun w => and_congr (C.lev w) ((E.isPrimeSet_P le_rfl).stable.smul_mem_iff C.mem).not
  have s₁ := hΞ.spec S dS _ y Q₀ on le_rfl co fl ab ρ fun _ => rfl
  have s₂ := hΞ.spec S dS _ (y.pull π) Q (e1.symm ▸ on) (by rw [e1]) co' fl' (e1.symm ▸ ab') ρ' fun g => by
    show ρ (C.onG g) = _
    have eχ : ((y.pull π).snd.chr (S.toCl g) : R) = y.snd.chr (S.toCl (C.onG g)) := by
      rw [← C.onCl_toCl]
      simp only [Pt.snd, Pt.pull_pull, Pt.chr_pull]
      exact congrArg (fun a => (y.chr a : R)) (Prod.ext (map_one (torMap (n + 1) C.onH)) rfl)
    rw [eχ]
    simp only [Gal.GPt.mat, ex, et]
    rfl
  exact AdicCompletionLimits.associated_iff.2 (s₂.trans (sel.trans s₁.symm))

theorem katz_conj' (C : S.ConjBy S s) (P : Th.ComplexesTheorems) (P₂ : Th.BaseChangeTheorems) (hS : S.Large) (hd : S.IsDeep) (hθ : Th.IsKatz θ)
    (hs : S.IsSeedPt 𝔰) (e : 𝔰.comap (push O (torMap (n + 1) C.onH)) = 𝔰) [IsLocalRing R]
    (y : Pt O (S.Tor (n + 1) × S.LevelClassGroup) R) (on : Th.IsPointOfSheet y.fst) (hc : y.fst.centre ≤ 𝔰) (inv : y.fst.pull (torMap (n + 1) C.onH) = y.fst)
    (ht : tors O _ ≤ RingHom.ker y.snd) : Associated (θ.val S (y.pull ((torMap (n + 1) C.onH).prodMap C.onCl))) (θ.val S y) := by
  obtain ⟨θa, θb, ha, hb, h⟩ := (P.atLevel hS n).katz_conj s C.mem C.fld C.lev _ rfl 𝔰 hs (e.symm ▸ hs)
  have uq {𝔱 : Ideal (S.𝔸 O (n + 1))} {η : S.BoundedMeasures 𝔱} (k : Th.IsKatz η) (z : Pt O (S.Tor (n + 1) × S.LevelClassGroup) R) (o : Th.IsPointOfSheet z.fst)
      (c₁ : z.fst.centre ≤ 𝔰) (c₂ : z.fst.centre ≤ 𝔱) (t : tors O _ ≤ RingHom.ker z.snd) : Associated (η.val S z) (θ.val S z) := by
    have ez : z.pull ((S.toTor S (n + 1) le_rfl).prodMap (.id _)) = z := by
      rw [toTor_self]; exact z.pull_id
    exact P₂.katzUnique hS hS le_rfl le_rfl hd (fun w u v => (v u).elim) hθ k z o c₂
      (fun w hw a ha i => by rw [show S.loc w a = 1 from S.loc_of_not_mem hw, map_one, map_one]) t z ez.symm o c₁
  let c := torMap (n + 1) C.onH
  let π := c.prodMap C.onCl
  have e1 : (y.pull π).fst = y.fst := by rw [BaseChange₃.UniversalTwistPairs.fst_pull, inv]
  have t' : tors O _ ≤ RingHom.ker (y.pull π).snd := by
    refine ((y.pull π).snd.augIdeal_le_ker).2 fun a ha => ?_
    rw [BaseChange₃.UniversalTwistPairs.snd_pull, Pt.chr_pull]
    exact (y.snd.augIdeal_le_ker).1 ht _ ((CommGroup.mem_torsion _).2 (C.onCl.toMonoidHom.isOfFinOrder ((CommGroup.mem_torsion _).1 ha)))
  have k := h y on hc
  change Associated (θb.val S (y.pull π)) (θa.val S y) at k
  exact ((uq hb _ (e1 ▸ on) (e1 ▸ hc) (by rw [e1]; exact hc.trans_eq e.symm) t').symm.trans k).trans (uq ha y on hc hc ht)

theorem mass_conj {η : S.BoundedMeasures 𝔰} (r : Reduces η) (C : S.ConjBy S s) [IsLocalRing R] [IsNoetherianRing R]
    (ox : S.Over 𝔰 x) (inv : x.pull (torMap (n + 1) C.onH) = x) (dS : S.DeepLE S) (hγ : Axis S γ) (hconj : ∀ g : F.G, γ (C.onG g) = γ g)
    (hf : IsTestFn S f)
    (h : ∀ {A : Type} [CommRing A] [IsLocalRing A] [IsArtinianRing A] (g : R →+* A) (y : Pt O (S.Tor (n + 1) × S.LevelClassGroup) A),
      g.Finite → y.fst = x.map g → tors O _ ≤ RingHom.ker y.snd →
        Associated (η.val S (y.pull ((torMap (n + 1) C.onH).prodMap C.onCl))) (η.val S y)) :
    mass S γ j (fun g => f (s * g * s⁻¹)) η x = mass S γ j f η x := by
  obtain ⟨c, hc⟩ := hγ
  obtain ⟨U, hU⟩ := hf
  have ec : c.comp C.onCl = c := by
    refine ContinuousMonoidHom.ext fun a => ?_
    rw [← S.toCl_out a]
    show c (C.onCl _) = c _
    rw [C.onCl_toCl]
    exact Multiplicative.toAdd.injective (((hc.eq _).trans (hconj _)).trans (hc.eq _).symm)
  let ℓ := C.onCl
  let τ := torMap (n + 1) C.onH
  let π := τ.prodMap ℓ
  let U' := U.comap ℓ.toMonoidHom ℓ.continuous
  have hU' : TestBy S (fun g => f (s * g * s⁻¹)) U' :=
    { tors := fun a ha => hU.tors ((CommGroup.mem_torsion _).2 (ℓ.toMonoidHom.isOfFinOrder ((CommGroup.mem_torsion _).1 ha)))
      eq := fun g k hk => by
        have q := hU.eq (C.onG g) (C.onG k) (by rw [← C.onCl_toCl]; exact hk)
        rw [C.coe_onG, C.coe_onG] at q
        show f (s * _ * s⁻¹) = f (s * _ * s⁻¹)
        rw [← q]
        congr 1; group }
  let B := MonoidAlgebra R (S.LevelClassGroup ⧸ U.toSubgroup)
  have : Finite (S.LevelClassGroup ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  let κ := (levelMap R ℓ U' U fun _ h => h).toRingHom
  have fB : (algebraMap R B).Finite := RingHom.finite_algebraMap.2 inferInstance
  have : IsNoetherianRing B := IsNoetherianRing.of_finite R B
  let y : Pt O (S.Tor (n + 1) × S.LevelClassGroup) B := x.fin U
  have y1 : y.fst = x.map (algebraMap R B) := fin_fst x U
  have yV1 : (y.pull π).fst = y.fst := by
    rw [BaseChange₃.UniversalTwistPairs.fst_pull, y1, Pt.map_pull, inv]
  have oy : S.Over 𝔰 y.fst := by
    rw [y1]
    refine ⟨?_, fun a ha => (ox.isUnit a ha).map (algebraMap R B)⟩
    have := complete_of_finite ox.complete fB
    rwa [Ideal.map_map] at this
  have : IsAdicComplete ((S.eis O (n + 1)).map y.fst) B := oy.complete
  have oyV : S.Over 𝔰 (y.pull π).fst := yV1 ▸ oy
  obtain ⟨W₀, m₀, d₀, c₀⟩ := weier_reduce O n dS hc.axis
  let k := push O π
  have : IsLocalHom k := isLocalHom_push _
  have near₁ : Near y ((S.eis O (n + 1)).map y.fst) (W₀.map k.toRingHom) (η.weier c (y.pull π)) := by
    refine ⟨m₀.map _, fun i u => d₀ i ?_, ((isWeier_iff r dS hc.axis oyV).2 rfl).monic, fun i => ?_⟩
    · rw [m₀.natDegree_map, show (X - 1 : (Iwasawa O (S.Tor (n + 1) × S.LevelClassGroup))[X]) ^ W₀.natDegree = ((X - 1 : (Iwasawa O (S.Tor (n + 1) × S.LevelClassGroup))[X]) ^ W₀.natDegree).map k.toRingHom by simp,
        ← Polynomial.map_sub, coeff_map] at u
      exact isUnit_of_map_unit k _ u
    · have := c₀ r (y.pull π) oyV i
      rw [yV1] at this
      rw [coeff_map]
      exact this
  have near₀ : Near y ((S.eis O (n + 1)).map y.fst) W₀ (η.weier c y) :=
    ⟨m₀, d₀, ((isWeier_iff r dS hc.axis oy).2 rfl).monic, c₀ r y oy⟩
  have key : η.weier c (y.pull π) = η.weier c y := by
    refine Near.eq (p_mem_eis _) near₁ near₀ fun A _ _ _ g z fg hz => ?_
    let zV := z.pull (π.prodMap (.id (Multiplicative ℤ_[p])))
    have zV1 : zV.fst = (y.pull π).map g := by
      rw [← Pt.map_pull, ← hz]
      exact BaseChange₃.UniversalTwistPairs.pull_sq z fun _ => rfl
    have z11 : z.fst.fst = x.map (g.comp (algebraMap R B)) := by
      rw [hz, Pt.fst, Pt.map_pull, ← Pt.fst, y1, Pt.map_map]
    have fh : (g.comp (algebraMap R B)).Finite := fg.comp fB
    have oz : S.Over 𝔰 z.fst.fst := by
      rw [z11]
      refine ⟨?_, fun a ha => (ox.isUnit a ha).map (g.comp (algebraMap R B))⟩
      have := complete_of_finite ox.complete fh
      rwa [Ideal.map_map] at this
    have og : S.Over 𝔰 (y.map g).fst := hz ▸ oz
    have ozV : S.Over 𝔰 zV.fst.fst := by rw [zV1, Pt.fst, Pt.map_pull, ← Pt.fst, yV1]; exact og
    have aT : Associated (η.val S (z.along c)) ((η.weier c y).eval₂ g (z.snd.chr (.ofAdd 1) : A)) := by
      have := weier_associated r dS hc.axis (z := z) oz
      rwa [hz, weier_map r dS hc.axis oy g og, eval_map] at this
    have aV : Associated (η.val S (zV.along c)) ((η.weier c (y.pull π)).eval₂ g (z.snd.chr (.ofAdd 1) : A)) := by
      have := weier_associated r dS hc.axis (z := zV) ozV
      have es : zV.snd = z.snd := BaseChange₃.UniversalTwistPairs.pull_tri z fun _ => Prod.ext (Prod.ext (map_one τ) (map_one ℓ)) rfl
      rwa [es, zV1, weier_map r dS hc.axis oyV g (zV1 ▸ ozV), eval_map] at this
    have ea : zV.along c = (z.along c).pull π :=
      BaseChange₃.UniversalTwistPairs.pull_sq z fun a => Prod.ext rfl (DFunLike.congr_fun ec a.2).symm
    have e1 : (z.along c).fst = z.fst.fst := BaseChange₃.UniversalTwistPairs.pull_sq z fun _ => Prod.ext rfl (map_one c)
    have tk : tors O _ ≤ RingHom.ker (z.along c).snd := by
      refine ((z.along c).snd.augIdeal_le_ker).2 fun t ht => ?_
      have c1 : c t = 1 := by
        refine Multiplicative.toAdd.injective ?_
        obtain ⟨m, m0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (c.toMonoidHom.isOfFinOrder ht)
        have e2 : (m : ℤ_[p]) * (c t).toAdd = 0 := by
          have := congrArg Multiplicative.toAdd e
          simpa [nsmul_eq_mul] using this
        simpa [m0.ne'] using e2
      have tU : t ∈ U := hU.tors ((CommGroup.mem_torsion _).2 ht)
      rw [Pt.snd, Pt.along, Pt.pull_pull, Pt.chr_pull]
      show z.chr ((1, t), c t) = 1
      rw [c1]
      have : z.chr ((1, t), 1) = z.fst.chr (1, t) := by rw [Pt.fst, Pt.chr_pull]; rfl
      rw [this, hz]
      refine Units.ext ?_
      show g ((x.fin U).chr (1, t) : B) = 1
      rw [fin_chr_one x U tU, map_one]
    rw [ea] at aV
    exact ((aV.symm.trans (h _ (z.along c) fh (e1.trans z11) tk)).trans aT).eq_zero_iff
  rw [mass_eq r dS ox hc hU', mass_eq r dS ox hc hU]
  have oU' : S.Over 𝔰 (x.fin U').fst := by
    rw [fin_fst]
    have : Finite (S.LevelClassGroup ⧸ U'.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U'.isOpen
    refine ⟨?_, fun a ha => (ox.isUnit a ha).map (algebraMap R (MonoidAlgebra R (S.LevelClassGroup ⧸ U'.toSubgroup)))⟩
    have := complete_of_finite ox.complete (g := algebraMap R (MonoidAlgebra R (S.LevelClassGroup ⧸ U'.toSubgroup))) (RingHom.finite_algebraMap.2 inferInstance)
    rwa [Ideal.map_map] at this
  have fp : y.pull π = (x.fin U').map κ := by
    show (x.fin U).pull (τ.prodMap ℓ) = _
    rw [← show ((x.fin U).pull (τ.prodMap (.id _))).pull (.prodMap (.id _) ℓ) = (x.fin U).pull (τ.prodMap ℓ) from
      BaseChange₃.UniversalTwistPairs.pull_tri _ fun _ => rfl]
    rw [show (x.fin U).pull (τ.prodMap (.id _)) = x.fin U by
      conv_rhs => rw [← inv]
      rw [Pt.fin, Pt.fin, Pt.map_pull, ← Pt.germ_pull]]
    rw [Pt.fin, Pt.fin, Pt.map_pull, ← Pt.germ_push, Pt.map_map, Pt.map_map]
    refine congrArg _ (RingHom.ext fun a => ?_)
    exact proj_push _ _ _ (fun _ h => h) a
  conv_rhs => rw [← key, fp, weier_map r dS hc.axis oU' κ (fp ▸ oyV), psum_map κ ((isWeier_iff r dS hc.axis oU').2 rfl).monic]
  show _ = (MonoidAlgebra.coeff (κ _)).sum fun a m => f (S.out a.out) • m
  rw [show ∀ b, MonoidAlgebra.coeff (κ b) = (MonoidAlgebra.coeff b).mapDomain
    (QuotientGroup.map U'.toSubgroup U.toSubgroup ℓ.toMonoidHom fun _ h => h) from fun b => rfl,
    Finsupp.sum_mapDomain_index (fun _ => smul_zero _) (fun _ _ _ => smul_add _ _ _)]
  refine Finsupp.sum_congr fun a _ => congrArg (· • _) ?_
  have g1 : (QuotientGroup.mk (ℓ a.out) : S.LevelClassGroup ⧸ U.toSubgroup) = QuotientGroup.map U'.toSubgroup U.toSubgroup ℓ.toMonoidHom (fun _ h => h) a := by
    conv_rhs => rw [← QuotientGroup.out_eq' a]
    rfl
  rw [← g1]
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup (ℓ a.out)
  rw [hu]
  have hh : S.toCl (C.onG (S.out a.out)) = ℓ a.out := by rw [← C.onCl_toCl, S.toCl_out]
  conv_rhs => rw [show S.out (ℓ a.out * u) = C.onG (S.out a.out) * ((C.onG (S.out a.out))⁻¹ * S.out (ℓ a.out * u)) from (mul_inv_cancel_left _ _).symm]
  push_cast
  rw [← C.coe_onG]
  exact (hU.eq (C.onG (S.out a.out)) ((C.onG (S.out a.out))⁻¹ * S.out (ℓ a.out * u)) (by rw [map_mul, map_inv, S.toCl_out, hh, inv_mul_cancel_left]; exact u.2)).symm

theorem isTestFn_conj (C : S.ConjBy S s) (hf : IsTestFn S f) : IsTestFn S fun g => f (s * g * s⁻¹) := by
  obtain ⟨U, hU⟩ := hf
  refine ⟨U.comap C.onCl.toMonoidHom C.onCl.continuous,
    { tors := fun a ha => hU.tors ((CommGroup.mem_torsion _).2 (C.onCl.toMonoidHom.isOfFinOrder ((CommGroup.mem_torsion _).1 ha)))
      eq := fun g k hk => by
        have q := hU.eq (C.onG g) (C.onG k) (by rw [← C.onCl_toCl]; exact hk)
        rw [C.coe_onG, C.coe_onG] at q
        show f (s * _ * s⁻¹) = f (s * _ * s⁻¹)
        rw [← q]
        congr 1; group }⟩

theorem nu_conj' {F' : Fld E} {S' : F'.Lev} {ψ : F.G → ZMod p} [IsLocalRing R] (P : Th.ComplexesTheorems) (P₂ : Th.BaseChangeTheorems) (hA : PartA Th n) (hF : F.F1)
    (hs : S.HasStep S' ψ) (hx : OnChain Th x) (ht : S.IsTransverse (S.ratios x.centre) ψ)
    (hx' : OnChain Th (x.pull (S'.toTor S _ hs.step.le))) (hγ : Axis S γ) (hγ' : Axis S' γ) (hf : IsTestFn S' f) (h : s ∈ F.G) :
    nu Th γ j (fun g => f (s * g * s⁻¹)) (x.pull (S'.toTor S _ hs.step.le)) = nu Th γ j f (x.pull (S'.toTor S _ hs.step.le)) := by
  let g₀ : F.G := ⟨s, h⟩
  have C : S'.ConjBy S' s := ArtinAllFields.EisensteinContinuation₃.SU.cj hs g₀
  have hf' := isTestFn_conj C hf
  let τ := S'.toTor S (n + 1) hs.step.le
  set x' := x.pull τ with hx'def
  have dS : S'.DeepLE S' := ⟨le_rfl, fun w a b => (b a).elim⟩
  have hC' : Th.Carries S' n := PartA.carries P (fun {_ _ _} a => hA a) hs.step.f1.2 hx'.deep hx'.large
  obtain ⟨θ, hθ⟩ := (P.atLevel hx'.large n).exists_katz x'.centre hx'.on.near.seed
  obtain ⟨Ξ, hΞ⟩ := exists_selmer P hC' ⟨hs.step.f1.2, hx'.deep, hx'.large, hx'.on.near.seed, hx'.chain⟩
  have eν {f₁ : 𝔾 p → ℤ} (h₁ : IsTestFn S' f₁) :
      nu Th γ j f₁ x' = mass S' γ j f₁ θ x' - mass S' γ j f₁ Ξ x' :=
    nu_eq' P P₂ hA hs.step.f1.2 hθ hΞ le_rfl hx'
      (fun w hw a ha i => by rw [show S'.loc w a = 1 from S'.loc_of_not_mem hw, map_one, map_one])
      (by rw [toTor_self]; exact x'.pull_id.symm) hx'.on le_rfl hγ' h₁
  have ec : ∀ g : F'.G, γ (C.onG g) = γ g := by
    intro g
    obtain ⟨c, hc⟩ := hγ
    have e : ((g₀ * ⟨g.1, hs.step.le g.2⟩ * g₀⁻¹ : F.G) : 𝔾 p) = C.onG g := by rw [C.coe_onG]; rfl
    rw [← e]
    refine (hc.eq _).symm.trans (.trans ?_ (hc.eq ⟨g.1, hs.step.le g.2⟩))
    simp [mul_comm (S.toCl g₀)]
  have eτ (a : S'.Tor (n + 1)) : τ (torMap (n + 1) C.onH a) = τ a := by
    have eH : (S'.mapH S hs.step.le).toMonoidHom.comp C.onH.toMonoidHom = (S'.mapH S hs.step.le).toMonoidHom := by
      refine ArtinAllFields.Fld.Lev.hom_ext (S := S') fun w hw b hb => ?_
      show S'.mapH S hs.step.le (S'.levelConjugationHom S' s _ (S'.loc w b)) = S'.mapH S hs.step.le (S'.loc w b)
      rw [S'.levelConjugationHom_loc S' _ hw hb.2, S'.levelNormHom_loc S hs.step.le ((C.lev w).2 hw) ((C.fld b).2 hb.2),
        S'.levelNormHom_loc S hs.step.le hw hb.2, S.loc_smul h]
    exact funext fun i => DFunLike.congr_fun eH (a i)
  obtain ⟨X, _, _, x₀, sh, hc, -, lift⟩ :=
    (show IsChainPt x.centre from ⟨hF, hx.deep, hx.large, hx.on.near.seed, hx.chain⟩).exists_sheet P
  obtain ⟨on₀, noeth, -⟩ := sh.spec P hx.large
  obtain ⟨g, eg, -⟩ := lift R x hx.on le_rfl
  let y := x₀.pull τ
  have cy : y.centre = x'.centre := by
    show (x₀.centre).comap _ = (x.centre).comap _
    rw [hc]
  have oy : Th.IsPointOfSheet y := (P₂.baseChange hs x₀ on₀ (hc.symm ▸ ht) y rfl (cy.symm ▸ hx'.on.near.seed)).1
  have inv : y.pull (torMap (n + 1) C.onH) = y := BaseChange₃.UniversalTwistPairs.pull_tri x₀ eτ
  have ov : S'.Over x'.centre y := oy.near.over cy.le
  have einv : x'.centre.comap (push O (torMap (n + 1) C.onH)) = x'.centre := by
    rw [← cy]
    conv_rhs => rw [← inv]
    rfl
  have ex : x' = y.map g := by rw [hx'def, eg, Pt.map_pull]
  have o' : S'.Over x'.centre (y.map g) := ex ▸ hx'.on.near.over le_rfl
  have eA {A : Type} [CommRing A] [IsLocalRing A] (g : X →+* A) (z : Pt O (S'.Tor (n + 1) × S'.LevelClassGroup) A) (fh : g.Finite)
      (hz : z.fst = y.map g) : Th.IsPointOfSheet z.fst ∧ z.fst.centre = x'.centre ∧ z.fst.pull (torMap (n + 1) C.onH) = z.fst := by
    let _ := g.toAlgebra
    have : Algebra.IsIntegral X A := ⟨fh.to_isIntegral⟩
    have : IsLocalHom g := ⟨fun a ha => by_contra fun h' => by
      have e := IsLocalRing.eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := X) (maximalIdeal A))
      exact (IsLocalRing.notMem_maximalIdeal.2 ha) (show a ∈ (maximalIdeal A).comap (algebraMap X A) by rw [e]; exact h')⟩
    rw [hz]
    exact ⟨P.on_map hx'.large oy (oy.near.map_finite fh), (y.centre_map g).trans cy, by rw [Pt.map_pull, inv]⟩
  have kθ : mass S' γ j (fun g => f (s * g * s⁻¹)) θ y = mass S' γ j f θ y :=
    mass_conj hθ.reduces C ov inv dS hγ' ec hf fun g z fh hz ht => by
      obtain ⟨a, b, c⟩ := eA g z fh hz
      exact katz_conj' C P P₂ hx'.large hx'.deep hθ hx'.on.near.seed einv z a b.le c ht
  have kΞ : mass S' γ j (fun g => f (s * g * s⁻¹)) Ξ y = mass S' γ j f Ξ y :=
    mass_conj hΞ.reduces C ov inv dS hγ' ec hf fun g z fh hz ht => by
      obtain ⟨a, b, c⟩ := eA g z fh hz
      exact selmer_conj C P hC' hΞ z a b c
  have m {η : S'.BoundedMeasures x'.centre} (r : Reduces η) {f₁ : 𝔾 p → ℤ} (h₁ : IsTestFn S' f₁) :
      mass S' γ j f₁ η x' = g (mass S' γ j f₁ η y) :=
    (congrArg (mass S' γ j f₁ η) ex).trans (mass_map r dS ov hγ' h₁ g o')
  rw [eν hf', eν hf, m hθ.reduces hf', m hθ.reduces hf, m hΞ.reduces hf', m hΞ.reduces hf, kθ, kΞ]

end ArtinAllFieldsProofs.DistinguishedPolynomialComparison.ConjugationInvariance₂
