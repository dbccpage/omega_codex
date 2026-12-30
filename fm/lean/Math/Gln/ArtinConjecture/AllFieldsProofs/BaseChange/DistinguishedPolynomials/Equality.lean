import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.DistinguishedPolynomials.Level
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.DistinguishedPolynomialComparison
open ArtinSoluble ArtinAllFields
open Gal Iwasawa IsLocalRing ArtinAllFields.EisensteinLadder ArtinAllFields.Fld.Lev Polynomial
variable {p : ℕ} [hpr : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {n : ℕ} {S T : F.Lev} {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ Ξ : S.BoundedMeasures 𝔰}
  {γ : 𝔾 p → ℤ_[p]} {j : ℕ} {f : 𝔾 p → ℤ} {x : Pt O (S.Tor (n + 1)) R}

theorem fin_chr_one (x : Pt O (S.Tor (n + 1)) R) (U : OpenSubgroup T.LevelClassGroup) {t : T.LevelClassGroup} (ht : t ∈ U) :
    ((x.fin U).chr (1, t) : MonoidAlgebra R (T.LevelClassGroup ⧸ U.toSubgroup)) = 1 := by
  show proj U ((x.germ T.LevelClassGroup).chr (1, t) : Iwasawa R T.LevelClassGroup) = 1
  simp [Pt.germ, Pt.coe_chr, proj_of]
  rw [(QuotientGroup.eq_one_iff t).2 ht]
  rfl

theorem mass_same {𝔱 : Ideal (T.𝔸 O (n + 1))} {η : T.BoundedMeasures 𝔱} (rθ : Reduces θ) (rη : Reduces η) (le : S.DeepLE T)
    [IsLocalRing R] [IsNoetherianRing R] {x' : Pt O (T.Tor (n + 1)) R} (ox' : T.Over 𝔱 x')
    (ox : S.Over 𝔰 (x'.pull (S.toTor T _ le_rfl)))
    (ei : (S.eis O (n + 1)).map (x'.pull (S.toTor T _ le_rfl)) ≤ (T.eis O (n + 1)).map x') (hγ : Axis T γ) (hf : IsTestFn T f)
    (h : ∀ {A : Type} [CommRing A] [IsLocalRing A] [IsArtinianRing A] (g : R →+* A) (y : Pt O (T.Tor (n + 1) × T.LevelClassGroup) A),
      g.Finite → y.fst = x'.map g → tors O _ ≤ RingHom.ker y.snd →
        Associated (η.val T y) (θ.val T (y.pull ((S.toTor T _ le_rfl).prodMap (.id _))))) :
    mass T γ j f η x' = mass T γ j f θ (x'.pull (S.toTor T _ le_rfl)) := by
  obtain ⟨c, hc⟩ := hγ
  obtain ⟨U, hU⟩ := hf
  let τ := S.toTor T (n + 1) le_rfl
  let π := τ.prodMap (ContinuousMonoidHom.id T.LevelClassGroup)
  let B := MonoidAlgebra R (T.LevelClassGroup ⧸ U.toSubgroup)
  have : Finite (T.LevelClassGroup ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  have fB : (algebraMap R B).Finite := RingHom.finite_algebraMap.2 inferInstance
  have : IsNoetherianRing B := IsNoetherianRing.of_finite R B
  have dT : T.DeepLE T := ⟨le_rfl, fun w a b => (b a).elim⟩
  let y' : Pt O (T.Tor (n + 1) × T.LevelClassGroup) B := x'.fin U
  let y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) B := (x'.pull τ).fin U
  have ey : y = y'.pull π := by
    show (x'.pull τ).fin U = (x'.fin U).pull π
    rw [Pt.fin, Pt.fin, Pt.map_pull, ← Pt.germ_pull]
  have y1' : y'.fst = x'.map (algebraMap R B) := fin_fst x' U
  have y1 : y.fst = (x'.pull τ).map (algebraMap R B) := fin_fst _ U
  have oy' : T.Over 𝔱 y'.fst := by
    rw [y1']
    refine ⟨?_, fun a ha => (ox'.isUnit a ha).map (algebraMap R B)⟩
    have := complete_of_finite ox'.complete fB
    rwa [Ideal.map_map] at this
  have oy : S.Over 𝔰 y.fst := by
    rw [y1]
    refine ⟨?_, fun a ha => (ox.isUnit a ha).map (algebraMap R B)⟩
    have := complete_of_finite ox.complete fB
    rwa [Ideal.map_map] at this
  have : IsAdicComplete ((T.eis O (n + 1)).map y'.fst) B := oy'.complete
  have ei' : (S.eis O (n + 1)).map y.fst ≤ (T.eis O (n + 1)).map y'.fst := by
    have := Ideal.map_mono (f := algebraMap R B) ei
    rw [Ideal.map_map, Ideal.map_map] at this
    rw [y1, y1']; exact this
  obtain ⟨W₀, m₀, d₀, c₀⟩ := weier_reduce O n le hc.axis
  obtain ⟨W₁, m₁, d₁, c₁⟩ := weier_reduce O n dT hc.axis
  let k := push O π
  have : IsLocalHom k := isLocalHom_push _
  have nθ : Near y' ((T.eis O (n + 1)).map y'.fst) (W₀.map k.toRingHom) (θ.weier c y) := by
    refine ⟨m₀.map _, fun i u => d₀ i ?_, ((isWeier_iff rθ le hc.axis oy).2 rfl).monic, fun i => ?_⟩
    · rw [m₀.natDegree_map, show (X - 1 : (Iwasawa O (T.Tor (n + 1) × T.LevelClassGroup))[X]) ^ W₀.natDegree = ((X - 1 : (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup))[X]) ^ W₀.natDegree).map k.toRingHom by simp,
        ← Polynomial.map_sub, coeff_map] at u
      exact isUnit_of_map_unit k _ u
    · have := ei' (c₀ rθ y oy i)
      rw [coeff_map]
      simp only [ey] at this ⊢
      exact this
  have nη : Near y' ((T.eis O (n + 1)).map y'.fst) W₁ (η.weier c y') :=
    ⟨m₁, d₁, ((isWeier_iff rη dT hc.axis oy').2 rfl).monic, c₁ rη y' oy'⟩
  have key : η.weier c y' = θ.weier c y := by
    refine Near.eq (p_mem_eis _) nη nθ fun A _ _ _ g z fg hz => ?_
    let z₀ := z.pull (π.prodMap (.id (Multiplicative ℤ_[p])))
    have z₀1 : z₀.fst = y.map g := by
      rw [ey, ← Pt.map_pull, ← hz]
      exact BaseChange₃.UniversalTwistPairs.pull_sq z fun _ => rfl
    have z11 : z.fst.fst = x'.map (g.comp (algebraMap R B)) := by
      rw [hz, Pt.fst, Pt.map_pull, ← Pt.fst, y1', Pt.map_map]
    have fh : (g.comp (algebraMap R B)).Finite := fg.comp fB
    have oz : T.Over 𝔱 z.fst.fst := by
      rw [z11]
      refine ⟨?_, fun a ha => (ox'.isUnit a ha).map (g.comp (algebraMap R B))⟩
      have := complete_of_finite ox'.complete fh
      rwa [Ideal.map_map] at this
    have oz₀ : S.Over 𝔰 z₀.fst.fst := by
      have e : z₀.fst.fst = (x'.pull τ).map (g.comp (algebraMap R B)) := by
        rw [z₀1, Pt.fst, Pt.map_pull, ← Pt.fst, y1, Pt.map_map]
      rw [e]
      refine ⟨?_, fun a ha => (ox.isUnit a ha).map (g.comp (algebraMap R B))⟩
      have := complete_of_finite ox.complete fh
      rwa [Ideal.map_map] at this
    have e1 : (z.along c).fst = z.fst.fst := BaseChange₃.UniversalTwistPairs.pull_sq z fun _ => Prod.ext rfl (map_one c)
    have aη : Associated (η.val T (z.along c)) ((η.weier c y').eval₂ g (z.snd.chr (.ofAdd 1) : A)) := by
      have := weier_associated rη dT hc.axis (z := z) oz
      rwa [hz, weier_map rη dT hc.axis oy' g (hz ▸ oz), eval_map] at this
    have aθ : Associated (θ.val T (z₀.along c)) ((θ.weier c y).eval₂ g (z.snd.chr (.ofAdd 1) : A)) := by
      have := weier_associated rθ le hc.axis (z := z₀) oz₀
      have es : z₀.snd = z.snd := BaseChange₃.UniversalTwistPairs.pull_tri z fun _ => Prod.ext (Prod.ext (map_one τ) rfl) rfl
      rwa [es, z₀1, weier_map rθ le hc.axis oy g (z₀1 ▸ oz₀), eval_map] at this
    have ea : z₀.along c = (z.along c).pull π := BaseChange₃.UniversalTwistPairs.pull_sq z fun _ => rfl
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
      show g ((x'.fin U).chr (1, t) : B) = 1
      rw [fin_chr_one x' U tU, map_one]
    rw [ea] at aθ
    exact ((aη.symm.trans (h _ (z.along c) fh (e1.trans z11) tk)).trans aθ).eq_zero_iff
  rw [mass_eq rη dT ox' hc hU, mass_eq rθ le ox hc hU]
  exact congrArg (fun W => (psum j W).coeff.sum fun a m => f (T.out a.out) • m) key

theorem nu_eq' (P : Th.ComplexesTheorems) (P₂ : Th.BaseChangeTheorems) (hA : PartA Th n) (hF : F.F1) [IsLocalRing R] (hθ : Th.IsKatz θ) (hΞ : IsSelmer Th Ξ)
    (le : S ≤ T) {x' : Pt O (T.Tor (n + 1)) R} (h' : OnChain Th x') (hu : T.Unr S x') (e : x = x'.pull (S.toTor T _ le_rfl))
    (hx : Th.IsPointOfSheet x) (hs : x.centre ≤ 𝔰) (hγ : Axis T γ) (hf : IsTestFn T f) :
    nu Th γ j f x' = mass T γ j f θ x - mass T γ j f Ξ x := by
  have hS := hΞ.seed.large
  have hC : Th.Carries S n := PartA.carries P (fun {_ _ _} a => hA a) hF hΞ.seed.deep hS
  have hC' : Th.Carries T n := PartA.carries P (fun {_ _ _} a => hA a) hF h'.deep h'.large
  have d : S.DeepLE T := h'.deep.deepLE le
  have dT : T.DeepLE T := ⟨le_rfl, fun w a b => (b a).elim⟩
  have cp : IsChainPt x'.centre := ⟨hF, h'.deep, h'.large, h'.on.near.seed, h'.chain⟩
  have ex : ∃ r, ∃ θ' Ξ' : T.BoundedMeasures x'.centre, Th.IsKatz θ' ∧ IsSelmer Th Ξ' ∧ r = mass T γ j f θ' x' - mass T γ j f Ξ' x' := by
    obtain ⟨θ', a⟩ := (P.atLevel h'.large n).exists_katz x'.centre h'.on.near.seed
    obtain ⟨Ξ', b⟩ := exists_selmer P hC' cp
    exact ⟨_, θ', Ξ', a, b, rfl⟩
  obtain ⟨θ', Ξ', hθ', hΞ', er⟩ := Classical.epsilon_spec ex
  rw [show nu Th γ j f x' = _ from er]
  obtain ⟨X, _, _, x₀, sh, hc, -, lift⟩ := cp.exists_sheet P
  obtain ⟨on₀, noeth, -⟩ := sh.spec P h'.large
  obtain ⟨g, eg, -⟩ := lift R x' h'.on le_rfl
  let J : Ideal X := Ideal.span {r | ∃ w ∉ S, ∃ a ∈ w.I, ∃ i, r = (x₀.chr (T.emb i (T.loc w a)) : X) - 1}
  have Jg : J ≤ RingHom.ker g := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨w, hw, a, ha, i, rfl⟩
    have := hu w hw a ha i
    rw [eg] at this
    simpa [sub_eq_zero] using congrArg Units.val this
  have : Nontrivial (X ⧸ J) := Ideal.Quotient.nontrivial_iff.2 fun e => RingHom.ker_ne_top g (top_le_iff.1 (e ▸ Jg))
  have : IsLocalRing (X ⧸ J) := .of_surjective' _ Ideal.Quotient.mk_surjective
  let q := Ideal.Quotient.mk J
  have : IsLocalHom q := .of_surjective q Ideal.Quotient.mk_surjective
  let g₁ : X ⧸ J →+* R := Ideal.Quotient.lift J g fun a ha => Jg ha
  let y' := x₀.map q
  have ny' : T.Near y' := on₀.near.map_finite (.of_surjective q Ideal.Quotient.mk_surjective)
  have oy' : Th.IsPointOfSheet y' := P.on_map h'.large on₀ ny'
  have cy' : y'.centre = x'.centre := (x₀.centre_map q).trans hc
  have ey' : x' = y'.map g₁ := by rw [eg, Pt.map_map]; rfl
  have uy' : T.Unr S y' := fun w hw a ha i => Units.ext (sub_eq_zero.1 (by
    show q (x₀.chr (T.emb i (T.loc w a)) : X) - 1 = 0
    rw [← map_one q, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨w, hw, a, ha, i, rfl⟩)))
  let y := y'.pull (S.toTor T (n + 1) le_rfl)
  have cy : y.centre = x.centre := by
    rw [e]
    show (y'.centre).comap _ = (x'.centre).comap _
    rw [cy']
  obtain ⟨ei, -, nf⟩ := ny'.lower (P.hypU hS) (P.hypU h'.large) le uy'
  have ny : S.Near y := nf (by show S.IsSeed (S.ratios y.centre); rw [cy]; exact hx.near.seed.seed)
  have oy : Th.IsPointOfSheet y := ((P₂.levels hS h'.large le y' ny' uy' y rfl ny).on_iff.1 oy').1
  have ex' : x = y.map g₁ := by rw [e, ey', Pt.map_pull]
  have hsy : y.centre ≤ 𝔰 := cy.trans_le hs
  have ov' : T.Over x'.centre y' := ny'.over cy'.le
  have ov : S.Over 𝔰 y := ny.over hsy
  have eA {A : Type} [CommRing A] [IsLocalRing A] (h : X ⧸ J →+* A) (z : Pt O (T.Tor (n + 1) × T.LevelClassGroup) A) (fh : h.Finite)
      (hz : z.fst = y'.map h) :
      Th.IsPointOfSheet z.fst ∧ z.fst.centre ≤ x'.centre ∧ T.Unr S z.fst ∧
        Th.IsPointOfSheet (z.pull ((S.toTor T _ le_rfl).prodMap (.id _))).fst ∧ (z.pull ((S.toTor T _ le_rfl).prodMap (.id _))).fst.centre ≤ 𝔰 := by
    rw [BaseChange₃.UniversalTwistPairs.fst_pull, hz, show (y'.map h).pull (S.toTor T (n + 1) le_rfl) = y.map h from Pt.map_pull ..]
    refine ⟨P.on_map h'.large oy' (ny'.map_finite fh), (Pt.centre_map_le _ _).trans cy'.le,
      fun w hw a ha i => Units.ext ?_, P.on_map hS oy (ny.map_finite fh), (Pt.centre_map_le _ _).trans hsy⟩
    show h (y'.chr (T.emb i (T.loc w a)) : X ⧸ J) = 1
    rw [uy' w hw a ha i, Units.val_one, map_one]
  have kθ : mass T γ j f θ' y' = mass T γ j f θ y :=
    mass_same hθ.reduces hθ'.reduces d ov' ov ei hγ hf fun {A} _ _ _ h z fh hz ht => by
      obtain ⟨a, b, c, a₀, b₀⟩ := eA h z fh hz
      exact P₂.katzUnique hS h'.large le le_rfl h'.deep (fun w u v => (v u).elim) hθ hθ' z a b c ht _ rfl a₀ b₀
  have kΞ : mass T γ j f Ξ' y' = mass T γ j f Ξ y :=
    mass_same hΞ.reduces hΞ'.reduces d ov' ov ei hγ hf fun {A} _ _ _ h z fh hz ht => by
      obtain ⟨a, b, c, a₀, b₀⟩ := eA h z fh hz
      exact hΞ.unique P hC hΞ' P₂.levels hC' le dT z a b c _ rfl a₀ b₀
  have o1 : T.Over x'.centre (y'.map g₁) := ey' ▸ h'.on.near.over le_rfl
  have o2 : S.Over 𝔰 (y.map g₁) := ex' ▸ hx.near.over hs
  have a {η : T.BoundedMeasures x'.centre} (r : Reduces η) : mass T γ j f η x' = g₁ (mass T γ j f η y') :=
    (congrArg (mass T γ j f η) ey').trans (mass_map r dT ov' hγ hf g₁ o1)
  have b {η : S.BoundedMeasures 𝔰} (r : Reduces η) : mass T γ j f η x = g₁ (mass T γ j f η y) :=
    (congrArg (mass T γ j f η) ex').trans (mass_map r d ov hγ hf g₁ o2)
  rw [a hθ'.reduces, a hΞ'.reduces, b hθ.reduces, b hΞ.reduces, kθ, kΞ]

end ArtinAllFieldsProofs.DistinguishedPolynomialComparison
