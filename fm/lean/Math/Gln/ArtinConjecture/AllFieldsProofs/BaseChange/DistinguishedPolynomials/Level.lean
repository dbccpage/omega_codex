import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.DistinguishedPolynomials.Comparison
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.DistinguishedPolynomials.PowerSums
import Gln.ArtinConjecture.AllFields.BaseChange.Artin.Step
import Gln.ArtinConjecture.AllFields.BaseChange.Artin.UniversalTwist
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.WeierstrassPolynomials
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SelmerDeterminant
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Raising
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Local
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.DistinguishedPolynomialComparison
open ArtinSoluble ArtinAllFields
open Gal Iwasawa IsLocalRing ArtinAllFields.EisensteinLadder ArtinAllFields.Fld.Lev Polynomial
variable {p : ℕ} [hpr : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {n : ℕ} {S T V : F.Lev} {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ Ξ : S.BoundedMeasures 𝔰}
  {γ : 𝔾 p → ℤ_[p]} {j : ℕ} {f : 𝔾 p → ℤ} {x : Pt O (S.Tor (n + 1)) R}

theorem euler_rel (P : Th.ComplexesTheorems) (hC : Th.Carries S n) (hθ : Th.IsKatz θ) (hΞ : IsSelmer Th Ξ) (d : S.DeepLE T) (d' : T.DeepLE V)
    [IsLocalRing R] [IsArtinianRing R] (y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R) (o : Th.IsPointOfSheet y.fst) (l : y.fst.centre ≤ 𝔰) :
    Associated (θ.val V (y.pull (.prodMap (.id _) (lower d'.le))) * Ξ.val T y)
      (θ.val T y * Ξ.val V (y.pull (.prodMap (.id _) (lower d'.le)))) := by
  refine T.induction_add (P := fun V => ∀ h : T ≤ V, Associated (θ.val V (y.pull (.prodMap (.id _) (lower h))) * Ξ.val T y)
      (θ.val T y * Ξ.val V (y.pull (.prodMap (.id _) (lower h))))) d'.le (fun h => ?_) (fun U a b w m nU ih h => ?_) d'.le
  · rw [show lower h = .id _ from ContinuousMonoidHom.ext BaseChange₃.UniversalTwistPairs.lower_self, show y.pull (.prodMap (.id _) (.id _)) = y from y.pull_id]
  · obtain ⟨φ₀, hφ₀⟩ := w.exists_isFrob F.K
    let φ : F.G := ⟨φ₀, hφ₀.1⟩
    have hφ : w.IsFrob F.G φ := hφ₀
    have nT : w ∉ T := fun k => nU (a k)
    have dU : S.DeepLE U := d.trans ⟨a, fun w m => d'.deep w (b m)⟩
    set yU := y.pull (.prodMap (.id _) (lower a)) with hyU
    have e₁ : yU.fst = y.fst := by rw [hyU, BaseChange₃.UniversalTwistPairs.fst_pull, Pt.pull_id]
    have eθ := hθ.euler U dU w nU (d'.deep w m nT) φ hφ yU (by rwa [e₁]) (by rwa [e₁])
    have eΞ := hΞ.euler P hC dU nU (d'.deep w m nT) hφ yU (by rwa [e₁]) (by rwa [e₁])
    have ey : yU.pull (.prodMap (.id _) (lower (T := U.add w) fun _ => Or.inl)) = y.pull (.prodMap (.id _) (lower h)) :=
      BaseChange₃.UniversalTwistPairs.pull_tri y fun t => Prod.ext rfl (BaseChange₃.UniversalTwistPairs.lower_lower a (U.le_add w) t.2)
    rw [ey] at eθ eΞ
    rw [eθ]
    set e := Polynomial.eval (yU.snd.chr (U.toCl φ) : R) (Th.hecke yU.fst (F.prime w))
    have := (ih a).mul_left e
    rw [← mul_assoc, ← mul_left_comm] at this
    exact this.trans (eΞ.symm.mul_left _)

theorem testBy_comap (le : T ≤ V) {U : OpenSubgroup T.LevelClassGroup} (h : TestBy T f U) :
    TestBy V f (U.comap (lower le).toMonoidHom (lower le).continuous) where
  tors a ha := h.tors ((CommGroup.mem_torsion _).2 ((lower le).toMonoidHom.isOfFinOrder ((CommGroup.mem_torsion _).1 ha)))
  eq g k hk := h.eq g k (by simpa [OpenSubgroup.mem_comap, Sd.lower_toCl le] using hk)

theorem axisBy_lower (le : T ≤ V) {c : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p]} {c' : V.LevelClassGroup →ₜ* Multiplicative ℤ_[p]}
    (h : AxisBy T γ c) (h' : AxisBy V γ c') : c' = c.comp (lower le) := by
  refine ContinuousMonoidHom.ext fun a => ?_
  rw [← V.toCl_out a]
  show c' _ = c (lower le _)
  rw [Sd.lower_toCl]
  exact Multiplicative.toAdd.injective ((h'.eq _).trans (h.eq _).symm)

theorem fin_pull (x : Pt O (S.Tor (n + 1)) R) (le : T ≤ V) (U : OpenSubgroup T.LevelClassGroup) :
    (x.fin U).pull (.prodMap (.id _) (lower le)) =
      (x.fin (U.comap (lower le).toMonoidHom (lower le).continuous)).map
        (levelMap R (lower le) _ U fun _ h => h).toRingHom := by
  rw [Pt.fin, Pt.fin, Pt.map_pull, ← Pt.germ_push, Pt.map_map, Pt.map_map]
  refine congrArg _ (RingHom.ext fun a => ?_)
  exact proj_push _ _ _ (fun _ h => h) a

theorem p_mem_eis (x : Pt O (S.Tor (n + 1)) R) : (p : R) ∈ (S.eis O (n + 1)).map x := by
  have := Ideal.mem_map_of_mem x (show (p : S.𝔸 O (n + 1)) ∈ S.eis O (n + 1) from Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  rwa [map_natCast] at this

theorem fin_fst (x : Pt O (S.Tor (n + 1)) R) (U : OpenSubgroup T.LevelClassGroup) :
    (x.fin U).fst = x.map (algebraMap R (MonoidAlgebra R (T.LevelClassGroup ⧸ U.toSubgroup))) := by
  rw [Pt.fin, Pt.fst, Pt.map_pull, ← Pt.fst, Pt.germ_fst, Pt.map_map]
  exact congrArg _ (RingHom.ext fun a => (proj U).commutes a)

theorem mass_level_noeth (P : Th.ComplexesTheorems) (hC : Th.Carries S n) (hθ : Th.IsKatz θ) (hΞ : IsSelmer Th Ξ) (le : S.DeepLE T) (le' : T.DeepLE V)
    [IsLocalRing R] [IsNoetherianRing R] (hx : Th.IsPointOfSheet x) (hs : x.centre ≤ 𝔰) (hγ : Axis T γ) (hγ' : Axis V γ) (hf : IsTestFn T f) :
    mass V γ j f θ x - mass V γ j f Ξ x = mass T γ j f θ x - mass T γ j f Ξ x := by
  obtain ⟨c, hc⟩ := hγ
  obtain ⟨c', hc'⟩ := hγ'
  obtain ⟨U, hU⟩ := hf
  have leV : S.DeepLE V := le.trans le'
  have ec := axisBy_lower le'.le hc hc'
  let ℓ := lower le'.le
  let U' := U.comap ℓ.toMonoidHom ℓ.continuous
  let κ := (levelMap R ℓ U' U fun _ h => h).toRingHom
  let B := MonoidAlgebra R (T.LevelClassGroup ⧸ U.toSubgroup)
  have : Finite (T.LevelClassGroup ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  have ox : S.Over 𝔰 x := hx.near.over hs
  have fB : (algebraMap R B).Finite := RingHom.finite_algebraMap.2 inferInstance
  have : IsNoetherianRing B := IsNoetherianRing.of_finite R B
  let y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) B := x.fin U
  have y1 : y.fst = x.map (algebraMap R B) := fin_fst x U
  have oy : S.Over 𝔰 y.fst := by
    rw [y1]
    refine ⟨?_, fun a ha => (ox.isUnit a ha).map (algebraMap R B)⟩
    have := complete_of_finite ox.complete fB
    rwa [Ideal.map_map] at this
  have : IsAdicComplete ((S.eis O (n + 1)).map y.fst) B := oy.complete
  have yV1 : (y.pull (.prodMap (.id _) ℓ)).fst = y.fst := by rw [BaseChange₃.UniversalTwistPairs.fst_pull, Pt.pull_id]
  have oyV : S.Over 𝔰 (y.pull (.prodMap (.id _) ℓ)).fst := yV1 ▸ oy
  have rθ := hθ.reduces
  have rΞ := hΞ.reduces
  obtain ⟨W₀, m₀, d₀, c₀⟩ := weier_reduce O n le hc.axis
  obtain ⟨W₁, m₁, d₁, c₁⟩ := weier_reduce O n leV hc'.axis
  let k := push O ((ContinuousMonoidHom.id (S.Tor (n + 1))).prodMap ℓ)
  have : IsLocalHom k := isLocalHom_push _
  have near₁ {η : S.BoundedMeasures 𝔰} (r : Reduces η) :
      Near y ((S.eis O (n + 1)).map y.fst) (W₁.map k.toRingHom) (η.weier c' (y.pull (.prodMap (.id _) ℓ))) := by
    refine ⟨m₁.map _, fun i u => d₁ i ?_, ((isWeier_iff r leV hc'.axis oyV).2 rfl).monic, fun i => ?_⟩
    · rw [m₁.natDegree_map, show (X - 1 : (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup))[X]) ^ W₁.natDegree = ((X - 1 : (Iwasawa O (S.Tor (n + 1) × V.LevelClassGroup))[X]) ^ W₁.natDegree).map k.toRingHom by simp,
        ← Polynomial.map_sub, coeff_map] at u
      exact isUnit_of_map_unit k _ u
    · have := c₁ r (y.pull (.prodMap (.id _) ℓ)) oyV i
      rw [yV1] at this
      rw [coeff_map]
      exact this
  have near₀ {η : S.BoundedMeasures 𝔰} (r : Reduces η) : Near y ((S.eis O (n + 1)).map y.fst) W₀ (η.weier c y) :=
    ⟨m₀, d₀, ((isWeier_iff r le hc.axis oy).2 rfl).monic, c₀ r y oy⟩
  have key : θ.weier c' (y.pull (.prodMap (.id _) ℓ)) * Ξ.weier c y = Ξ.weier c' (y.pull (.prodMap (.id _) ℓ)) * θ.weier c y := by
    refine Near.eq (p_mem_eis _) ((near₁ rθ).mul (near₀ rΞ)) ((near₁ rΞ).mul (near₀ rθ)) fun A _ _ _ g z fg hz => ?_
    let zV := z.pull ((ContinuousMonoidHom.prodMap (.id _) ℓ).prodMap (.id (Multiplicative ℤ_[p])))
    have zV1 : zV.fst = (y.pull (.prodMap (.id _) ℓ)).map g := by
      rw [← Pt.map_pull, ← hz]
      exact BaseChange₃.UniversalTwistPairs.pull_sq z fun _ => rfl
    have z11 : z.fst.fst = x.map (g.comp (algebraMap R B)) := by
      rw [hz, Pt.fst, Pt.map_pull, ← Pt.fst, y1, Pt.map_map]
    have nz : S.Near z.fst.fst := z11 ▸ hx.near.map_finite (fg.comp fB)
    have onz : Th.IsPointOfSheet z.fst.fst := by rw [z11]; exact P.on_map hΞ.seed.large hx (z11 ▸ nz)
    have cz : z.fst.fst.centre ≤ 𝔰 := by rw [z11]; exact (Pt.centre_map_le _ _).trans hs
    have oz : S.Over 𝔰 z.fst.fst := nz.over cz
    have og : S.Over 𝔰 (y.map g).fst := hz ▸ oz
    have ozV : S.Over 𝔰 zV.fst.fst := by rw [zV1]; rw [Pt.fst, Pt.map_pull, ← Pt.fst, yV1]; exact og
    have aT {η : S.BoundedMeasures 𝔰} (r : Reduces η) :
        Associated (η.val T (z.along c)) ((η.weier c y).eval₂ g (z.snd.chr (.ofAdd 1) : A)) := by
      have := weier_associated r le hc.axis (z := z) oz
      rwa [hz, weier_map r le hc.axis oy g og, eval_map] at this
    have aV {η : S.BoundedMeasures 𝔰} (r : Reduces η) :
        Associated (η.val V (zV.along c'))
          ((η.weier c' (y.pull (.prodMap (.id _) ℓ))).eval₂ g (z.snd.chr (.ofAdd 1) : A)) := by
      have := weier_associated r leV hc'.axis (z := zV) ozV
      have es : zV.snd = z.snd := BaseChange₃.UniversalTwistPairs.pull_tri z fun _ => Prod.ext (Prod.ext rfl (map_one ℓ)) rfl
      rwa [es, zV1, weier_map r leV hc'.axis oyV g (zV1 ▸ ozV), eval_map] at this
    have ea : zV.along c' = (z.along c).pull (.prodMap (.id _) ℓ) := by
      subst ec
      exact BaseChange₃.UniversalTwistPairs.pull_sq z fun _ => rfl
    have e1 : (z.along c).fst = z.fst.fst := BaseChange₃.UniversalTwistPairs.pull_sq z fun _ => Prod.ext rfl (map_one c)
    have rel := euler_rel P hC hθ hΞ le le' (z.along c) (e1 ▸ onz) (e1 ▸ cz)
    rw [← ea] at rel
    rw [eval₂_mul, eval₂_mul]
    have q := (((aV rθ).symm.mul_mul (aT rΞ).symm).trans rel).trans ((aT rθ).mul_mul (aV rΞ))
    rw [mul_comm _ ((Ξ.weier c' _).eval₂ g _)] at q
    exact q.eq_zero_iff
  rw [mass_eq rθ leV ox hc' (testBy_comap le'.le hU), mass_eq rΞ leV ox hc' (testBy_comap le'.le hU), mass_eq rθ le ox hc hU,
    mass_eq rΞ le ox hc hU]
  have oU' : S.Over 𝔰 (x.fin U').fst := by
    rw [fin_fst]
    have : Finite (V.LevelClassGroup ⧸ U'.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U'.isOpen
    refine ⟨?_, fun a ha => (ox.isUnit a ha).map (algebraMap R (MonoidAlgebra R (V.LevelClassGroup ⧸ U'.toSubgroup)))⟩
    have := complete_of_finite ox.complete (g := algebraMap R (MonoidAlgebra R (V.LevelClassGroup ⧸ U'.toSubgroup))) (RingHom.finite_algebraMap.2 inferInstance)
    rwa [Ideal.map_map] at this
  let Φ : B →+ R :=
    { toFun := fun b => b.coeff.sum fun a m => f (T.out a.out) • m
      map_zero' := by simp
      map_add' := fun a b => by
        rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index'] <;> simp [smul_add] }
  have down {η : S.BoundedMeasures 𝔰} (r : Reduces η) :
      ((psum j (η.weier c' (x.fin U'))).coeff.sum fun a m => f (V.out a.out) • m) =
        Φ (psum j (η.weier c' (y.pull (.prodMap (.id _) ℓ)))) := by
    have fp : y.pull (.prodMap (.id _) ℓ) = (x.fin U').map κ := fin_pull x le'.le U
    rw [fp, weier_map r leV hc'.axis oU' κ (fp ▸ oyV), psum_map κ ((isWeier_iff r leV hc'.axis oU').2 rfl).monic]
    show _ = (MonoidAlgebra.coeff (κ _)).sum fun a m => f (T.out a.out) • m
    rw [show ∀ b, MonoidAlgebra.coeff (κ b) = (MonoidAlgebra.coeff b).mapDomain
      (QuotientGroup.map U'.toSubgroup U.toSubgroup ℓ.toMonoidHom fun _ h => h) from fun b => rfl,
      Finsupp.sum_mapDomain_index (fun _ => smul_zero _) (fun _ _ _ => smul_add _ _ _)]
    refine Finsupp.sum_congr fun a _ => congrArg (· • _) ?_
    have g1 : (QuotientGroup.mk (ℓ a.out) : T.LevelClassGroup ⧸ U.toSubgroup) = QuotientGroup.map U'.toSubgroup U.toSubgroup ℓ.toMonoidHom (fun _ h => h) a := by
      conv_rhs => rw [← QuotientGroup.out_eq' a]
      rfl
    rw [← g1]
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup (ℓ a.out)
    rw [hu]
    have hh : T.toCl (V.out a.out) = ℓ a.out := by rw [← Sd.lower_toCl le'.le, V.toCl_out]
    conv_rhs => rw [show T.out (ℓ a.out * u) = V.out a.out * ((V.out a.out)⁻¹ * T.out (ℓ a.out * u)) from (mul_inv_cancel_left _ _).symm]
    push_cast
    exact (hU.eq (V.out a.out) ((V.out a.out)⁻¹ * T.out (ℓ a.out * u)) (by rw [map_mul, map_inv, T.toCl_out, hh, inv_mul_cancel_left]; exact u.2)).symm
  rw [down rθ, down rΞ]
  show Φ _ - Φ _ = Φ _ - Φ _
  have := congrArg (fun W => Φ (psum j W)) key
  rw [psum_mul ((near₁ rθ).2.2.1) ((near₀ rΞ).2.2.1), psum_mul ((near₁ rΞ).2.2.1) ((near₀ rθ).2.2.1), map_add, map_add] at this
  rw [sub_eq_sub_iff_add_eq_add]
  exact this.trans (add_comm _ _)

theorem mass_level' (P : Th.ComplexesTheorems) (hC : Th.Carries S n) (hθ : Th.IsKatz θ) (hΞ : IsSelmer Th Ξ) (le : S.DeepLE T) (le' : T.DeepLE V)
    [IsLocalRing R] (hx : Th.IsPointOfSheet x) (hs : x.centre ≤ 𝔰) (hγ : Axis T γ) (hγ' : Axis V γ) (hf : IsTestFn T f) :
    mass V γ j f θ x - mass V γ j f Ξ x = mass T γ j f θ x - mass T γ j f Ξ x := by
  obtain ⟨X, _, _, x₀, sh, hc, -, lift⟩ := hΞ.seed.exists_sheet P
  obtain ⟨g, rfl, -⟩ := lift R x hx hs
  obtain ⟨on, noeth, -⟩ := sh.spec P hΞ.seed.large
  have o₀ := on.near.over hc.le
  have o := hx.near.over hs
  have hfV : IsTestFn V f := hf.elim fun U hU => ⟨_, testBy_comap le'.le hU⟩
  rw [mass_map hθ.reduces (le.trans le') o₀ hγ' hfV g o, mass_map hΞ.reduces (le.trans le') o₀ hγ' hfV g o,
    mass_map hθ.reduces le o₀ hγ hf g o, mass_map hΞ.reduces le o₀ hγ hf g o, ← map_sub, ← map_sub,
    mass_level_noeth P hC hθ hΞ le le' on hc.le hγ hγ' hf]

end ArtinAllFieldsProofs.DistinguishedPolynomialComparison
