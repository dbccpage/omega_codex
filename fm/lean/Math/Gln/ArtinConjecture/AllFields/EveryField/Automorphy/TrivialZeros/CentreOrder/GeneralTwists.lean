import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.CentreOrder.ThetaValue
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Twists
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.Lw
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.L.Op (Witt)
open Gal (wildLev frob tau)
open Pat (OO)
open scoped An

open RankInduction₂ (DistinguishedWildPrimes WildPrime 𝕋 high epow uT)
open Gal (Dec)
open EF.Companions₂ (HasOrderLEAlong CompleteFieldOverPadicComplex restrictToBase)
variable {p n : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W]
  [Ints p W] [Fits p W] {X : Rat.Ctx W A} {𝔨 : GlobalChoices₂ D.B} {𝔬 : FieldChoices 𝔨 X.𝔱.𝔫} {k : Kind (OO W) D} {u : DistinguishedWildPrimes D} (σ : Site k u) {C : CompleteFieldOverPadicComplex p}
  [CommRing R] [IsCNL R] [IsDomain R] [PComplete p R] [Algebra (OO W) R] [Module.Finite (OO W) R]
variable [CharZero R] [IsIntegrallyClosed R] [Algebra (Z2 p) R] [EF.Companions₂.Big D W] {ι : 𝕆 R →+* C} {x y : PlainUniversalRingEmpty (OO W) D (2 * D.b) →ₐ[OO W] R} {e : ℤ}

theorem h_gap (e : ℤ) (a b) (l : a < b) : D.h b + e + 2 ≤ D.h a + e := by have := D.h_gap l; have := D.two_le_κ; omega

theorem diag_eq {H 𝔠} (l : conditionSolutionIdeal (OO W) 0 H 𝔠 S ≤ RingHom.ker y) (v g i) : y (((uP (OO W) D Empty _).c v g).y i i) = y ((uP (OO W) D Empty _).δ v g i) :=
  (OrdinaryZero.eqns y _ (OrdinaryZero.le_conditionSolutionIdeal.trans l) v g).2.1 i

theorem isVal_comp {U U' : Type} [CommRing U] [CommRing U'] {𝔣 : RankInduction₂.Frame W n S} {𝔫} {h : _ →+* U} {h' : _ →+* U'} (φ : U →+* U') (e : φ.comp h = h') {I I'} {s : U' →+* R} {θ}
    (v : IsVal 𝔣 𝔫 h I (s.comp φ) θ) (a : MC.Simple 𝔣 𝔫 (I.comap h)) (a' : MC.Simple 𝔣 𝔫 (Ideal.comap h' I')) (pr : I'.IsPrime) (l : I ≤ I'.comap φ) (l' : I' ≤ RingHom.ker s) :
    IsVal 𝔣 𝔫 h' I' s θ := by
  subst e
  obtain ⟨-, K, _, g, val, rfl, v, k⟩ := v
  obtain ⟨L, _, g', rfl, -⟩ := LValueAlgebra.point I' pr
  obtain ⟨_, val', ⟨ei, c, -, e⟩, -⟩ := a'.on (g := g'.comp (φ.comp h)) rfl
  have v' : 𝔣.Has (𝔣.ord 𝔫) (g'.comp (φ.comp h)) val' := ⟨ei, c, e⟩
  refine ⟨l', L, _, g', val', rfl, v', fun T cen => ?_⟩
  obtain ⟨x, y, z⟩ := k T cen
  exact ⟨φ x, φ y, z.1, a.carry (g' := g'.comp φ) (a'.tight rfl) l v v' cen z.2.1, z.2.2⟩

variable (ι y e) in
structure IsTest {m : Emb p σ.v.K → ℤ} (γ : EF.Companions₂.Path σ.𝒯 𝔨.s C m) (o : ℕ) : Prop where
  rigid : ∀ s ∈ cmType σ.v.K 𝔨.s, An.bound D.h ≤ m s + e
  np : ∃ s t, m s ≠ m t
  coll : EF.Companions₂.collisionCount 𝔨.s (m · + e) D.h ≤ o
  centre : ∃ (i : _) (t : ℤ), ∀ w, (γ.χ (σ.𝒯.π (weilToGalois w))).1 * restrictToBase ι (y (σ.chr i (weilToGalois w))) = algebraMap _ C (Blk.mono (m · - D.h i) (recip w) * Blk.absK (recip w) ^ t)

theorem often (l1 : S.L1) (G : Gauss W ι) (V : Val S 𝔬 k (y.comp (toK _ D Empty _))) (wt : HasInertialWeight k u y D.h) (good : EF.Companions₂.Good 𝔬.X (𝔬.X ⊔ S) V.ρ) {𝔓 val}
    {m} {γ : EF.Companions₂.Path σ.𝒯 𝔨.s C m} {o} (c : IsTest σ ι y e γ o)
    (h : letI z : EF.Companions₂.ParallelLocusPoint (X.𝔱.fr _ S) X.𝔱.𝔫 𝔓 := ⟨R, G.z2, y, isLocal y, V.h ∘ TrivialZeroProductFormula.th _ _, val⟩
      Mild σ.𝒯 C z 𝔬 k.dual γ.toDir ∧ EF.Companions₂.determinantAtP σ.v (z.rep k.dual) = algebraMap R (𝕆 R) (V.ω σ))
    {a : D.K.G →* Rˣ} (has : S.Has a) (sm : ∀ g, (a g).1 - 1 ∈ maximalIdeal R)
    (loc : ∀ (v : D.B.PrimesAboveP D.K.K) s, (a (D.B.loc D.K.K v.emb s)).1 = padicIntHom p R (fixingCyclotomicCharacter s ^ if v = σ.v then e else 0).1) :
    EF.Companions₂.Often σ.𝒯 (wildLev D.K) (𝔬.X ⊔ S) fun T r =>
      HasOrderLEAlong (𝔬.M σ.v) (D.h · + e) (algebraMap R _ (V.ω σ)) (r.edge 𝔨.s (𝔬.M σ.v) (D.h · + e) (tw (T.desc a) (V.Θ T))) ι γ o := by
  obtain ⟨m, rfl⟩ : ∃ m' : _ → ℤ, (m' · - e) = m := ⟨(m · + e), by simp⟩
  obtain ⟨hb, np, coll, i, t, cen⟩ := c
  simp only [sub_add_cancel, Ne, sub_left_inj] at hb np coll
  have pt : IsPoint (restrictToBase ι) := G.point.comp _
  have δ (v g i) : y.comp (toK _ D Empty _) ((uP (OO W) D Empty _).δ v g i) = y ((uP (OO W) D Empty _).δ v g i) := congrArg y (JetLifting.f_δ JetLifting.map_toK_eq_plain ..)
  have wt : HasInertialWeight k u (y.comp (toK _ D Empty _)) D.h := fun g i m => (δ ..).trans (wt g i m)
  have ea (s) : (S.desc a (S.toCl.comp (D.B.loc D.K.K σ.v.emb) s)).1 = padicIntHom p R (fixingCyclotomicCharacter s ^ e).1 :=
    (congrArg Units.val (S.desc_toCl has _)).trans ((loc _ s).trans (by rw [if_pos rfl]))
  obtain ⟨ε, hε⟩ := exists_chars σ.𝒯 pt _ _ (fun g => by rw [← S.toCl_out g, S.desc_toCl has]; exact sm _) fun s _ => ea s
  have mε : IsMon ε (fun _ => e) e := isMon_iff.2 fun w => by rw [hε, ea, point_cyc pt]
  obtain ⟨η, hη⟩ := V.wild i.rev.rev
  obtain ⟨sη, hη⟩ := at_site σ η hη fun _ _ => res_δ ..
  obtain ⟨χ, hχ⟩ := exists_chars σ.𝒯 pt (t := D.h i.rev) (lπ σ.v) _ sη fun s z => by rw [hη, wt _ _ (OrdinaryZero.arg_mem σ s z), epow_eq, OrdinaryZero.ε_arg]
  have mχ : IsMon (γ.χ * χ) _ t := isMon_iff.2 fun w => .trans (congrArg ((γ.χ _).1 * ·) ((hχ _).trans (by rw [hη, δ, Fin.rev_rev]; rfl))) (cen w)
  obtain ⟨μ, T, r, dp, ht, hμ, M⟩ := h.1 m i.rev (t + e) (γ.χ * χ * ε) (by convert mχ.mul mε using 1; ext; simp only [D.h_rev, Pi.add_apply]; ring) hb np
  let γ' : EF.Companions₂.Path σ.𝒯 𝔨.s C m := ⟨γ.toDir, γ.χ * ε, by simpa only [Pi.add_def, sub_add_cancel] using type_mul γ.centre mε.type⟩
  obtain ⟨g, f, ex, ne, nd⟩ := M C ι γ' G.pt G.fits G.injective rfl fun s => by
    have := hχ s
    rw [hη, ← V.chars, AlgHom.comp_assoc, toK_comp_dataP_eq] at this
    exact ((congrArg (_ * ·) this.symm).trans (mul_right_comm (γ.χ _).1 (ε _).1 _)).trans (hμ _)
  rw [h.2] at ex
  have ord : HasOrderLEAlong (𝔬.M σ.v) D.h (algebraMap R _ (V.ω σ)) (r.1.edge 𝔨.s (𝔬.M σ.v) D.h (V.Θ T)) ι γ' o := by
    rw [TrivialZeroProductFormula.sys_unique V.sys (Classical.epsilon_spec ⟨_, V.sys⟩) (by rw [TrivialZeroProductFormula.zetaOfOperator_X]; exact dp.le)]
    exact ⟨g, f, ex, ne, mt (pow_dvd_pow _ (Nat.succ_le_succ coll)).trans nd⟩
  have gap (a b) (l : a < b) : D.h b + 2 ≤ D.h a := by simpa using h_gap (D := D) 0 a b l
  exact EF.Companions₂.often_twist good V.simple.deep l1 D.f1 (fun a b l => by have := gap a b l; omega) G.pt (one_le_bound _) (fun T T' l m => V.norm T m T' l)
    (V.cont σ G wt gap) hb np dp ht r.2.2 ord has sm loc rfl fun s => congrArg ((γ.χ _).1 * ·) (by rw [loc, if_pos rfl, ← ea]; exact (hε s).symm)

variable (W u) in
def Twists (j : ℤ) (P Q : Pl D Empty n R) : Prop := P.t = Q.t ∧ (∀ g, ∃ a : R, (P.x g).y = a • (Q.x g).y) ∧ (∀ v, ∃ a : R, (P.j v).y = a • (Q.j v).y) ∧
  ∀ v g, (P.c v g).y = (epow (OO W) g.1 (if v = u.1 then j else 0) : R) • (Q.c v g).y

variable (S 𝔬 ι y) in
structure IsLeg (dirs : Finset (EF.Companions₂.Dir σ.𝒯 𝔨.s)) : Prop where
  sol : conditionSolutionIdeal (OO W) 0 D.F (RankInduction₂.blk D 0) S ≤ RingHom.ker y
  reg : RegAt ((sheet X.𝔜 S _).comap (plainToLadder _ D _)) (RingHom.ker (y.comp (toK _ D Empty _)))
  low : Val S 𝔬 k (y.comp (toK _ D Empty _)) → ∀ {x : PlainUniversalRingEmpty (OO W) D (2 * D.b) →ₐ[OO W] R} (V : Val S 𝔬 k x) e,
    Twists W u (OrdinaryZero.sgn k e) ((uP (OO W) D Empty _).map x) ((uP (OO W) D Empty _).map y) → HasInertialWeight k u x (D.h · + e) ∧
    ∀ {m} {γ : EF.Companions₂.Path σ.𝒯 𝔨.s C m} {o}, γ.toDir ∈ dirs → IsTest σ ι y e γ o → EF.Companions₂.Often σ.𝒯 (wildLev D.K) (𝔬.X ⊔ S) fun T r =>
      HasOrderLEAlong (𝔬.M σ.v) (D.h · + e) (algebraMap R _ (V.ω σ)) (r.edge 𝔨.s (𝔬.M σ.v) (D.h · + e) (V.Θ T)) ι γ o

variable (C) in
theorem leg (inp : Inputs) (un : X.B.Under X.𝔜) (fx : ∀ w ∈ 𝔬.X, w.IsFixed) (dirs) : ∀ᶠ S in high A, ∃ Y : Set _, Y.Countable ∧
    ∀ (R : Type) [CommRing R] [IsCNL R] [IsDomain R] [PComplete p R] [Algebra (OO W) R] [Module.Finite (OO W) R] [CharZero R] [IsIntegrallyClosed R] [Algebra (Z2 p) R]
      (ι : 𝕆 R →+* C) (y : PlainUniversalRingEmpty (OO W) D (2 * D.b) →ₐ[OO W] R), Gauss W ι → X.B.P 0 _ 0 S ≤ RingHom.ker y → (∀ f ∈ Y, y f = 0 → f ∈ X.B.P 0 _ 0 S) → IsLeg S 𝔬 σ ι y dirs := by
  have hv : D.B.place σ.v.emb ∈ D.V := by
    obtain ⟨γ, pl, -⟩ := σ.conj
    have : u.1.1.place ∈ D.V := u.2
    rwa [← pl, ← inv_inv γ.1, ← D.B.place_mul, D.place_mem_V, map_mul, D.sgn_F γ.1⁻¹ (D.K_le_F γ⁻¹.2), mul_one, ← D.place_mem_V] at this
  filter_upwards [mild C inp un 𝔬 fx k.dual hv dirs, general un (2 * D.b) 0, EF.Companions₂.exists_gen X.𝔱.𝔫 inp un 0,
    (mem_inf_of_right (mem_principal_self _) : ∀ᶠ S in high A, S.Large)]
  rintro S M ⟨d₁, n₁, gen⟩ ex lg
  obtain ⟨Y, ct, M⟩ := M (X.𝔱.fr _ S)
  obtain ⟨z, hz⟩ := ex (X.𝔱.fr _ S)
  obtain ⟨d₂, n₂, map⟩ := hz.exists_map
  obtain ⟨d₃, n₃, tw⟩ := sys_twist 𝔬 k.dual hz.simple
  refine ⟨_, ((ct.insert (plainDataHom _ D _ d₃)).insert d₂).insert d₁, fun R _ _ _ _ _ _ _ nl _ ι y G le out => ?_⟩
  simp only [Set.forall_mem_insert] at out
  obtain ⟨o₁, o₂, o₃, out⟩ := out
  obtain ⟨reg, sep⟩ := gen R y le (mt o₁ n₁)
  have sol := hz.sol.trans le
  refine ⟨sol, reg, fun V x V' e t => ?_⟩
  have wt : HasInertialWeight k u y D.h := fun g i m => (OrdinaryZero.eqns y _ (OrdinaryZero.le_conditionSolutionIdeal.trans sol) u g).2.2 _ _ (Lo.blk_wt.2 ⟨⟨u.2, by omega, by omega⟩, by
    rw [σ.side, OrdinaryZero.sgn, ← neg_neg (D.h i), ← D.h_rev, Const.h]; split_ifs <;> simp [Const.N]⟩) m
  have := isLocal x
  have := isLocal (y.comp (toK _ D Empty _))
  obtain ⟨a, ha, loc⟩ := exists_tw V'.isPlain_closedPoint V.isPlain_closedPoint (Pl.uP_mem _) (Pl.uP_mem _) (diag_eq V'.flag) (diag_eq V.flag)
    (by rw [NearRatio.map_comp_toK]; exact sep) (by rw [NearRatio.map_comp_toK]; exact t)
  have δ (g i) : x ((uP (OO W) D Empty _).δ u g i) = epow (OO W) g.1 (OrdinaryZero.sgn k e) * y (toK _ D Empty _ ((uP (OO W) D Empty _).δ u g i)) :=
    (ha.δ u g i).trans (by rw [← loc, if_pos rfl]; rfl)
  refine ⟨fun g i m => ?_, fun {m γ o} dir c => ?_⟩
  · rw [δ, JetLifting.f_δ JetLifting.map_toK_eq_plain, wt g i m, show OrdinaryZero.sgn k (D.h i + e) = OrdinaryZero.sgn k e + OrdinaryZero.sgn k (D.h i) by unfold OrdinaryZero.sgn; split_ifs <;> ring]
    simp only [epow_eq, zpow_add, Units.val_mul, RingHom.map_mul]
  have val := isVal_comp (s := y.toRingHom) (toK (OO W) D Empty _).toRingHom (congrArg AlgHom.toRingHom toK_comp_dataP_eq) (TrivialZeroProductFormula.isVal_plain V.simple V.valueUnobstructed V.ab)
    (by have := V.simple; rwa [RankInduction₂.hecke, ← JetLifting.plainToLadder_data] at this) hz.simple (hz.ker ▸ RingHom.ker_isPrime z.s)
    (fun a m => hz.ker.le ((gen _ z.s hz.ker.ge (mt (hz.ker.le ·) n₁)).1.le m)) le
  let z' : EF.Companions₂.ParallelLocusPoint (X.𝔱.fr _ S) X.𝔱.𝔫 _ := ⟨R, G.z2, y, isLocal y, _, val⟩
  have det : EF.Companions₂.determinantAtP σ.v (z'.rep k.dual) = algebraMap R (𝕆 R) (V.ω σ) := by
    obtain ⟨φ, _, es, map⟩ := map z' nl (mt o₂ n₂)
    rw [← (map _ 𝔬 k.dual σ.v σ.𝒯 hv).1, EF.Companions₂.determinantAtP, hz.det_eq, ← 𝕆.of_C, 𝕆.map_of, PowerSeries.map_C, 𝕆.of_C, map_prod]
    refine congrArg (algebraMap R (𝕆 R)) (.trans (Fintype.prod_equiv (M := R) Fin.revPerm _ _ fun i => .trans ?_ (V.chars σ i _))
      ((congrArg Matrix.det (V.ρ_eq _)).trans (OrdinaryZero.det_rep σ _ V.flag)).symm)
    rw [AlgHom.comp_assoc, toK_comp_dataP_eq]; exact es _
  have O := often σ lg.l1 G V wt ⟨V.small le_sup_right (hz.good 𝔬 false).tame, le_sup_left, fx, D.fixed_K⟩ c ⟨M z' nl out _ dir, det⟩ (a := cond k.dual a⁻¹ a)
    (fun g m => by cases k.dual <;> simp [ha.has g m]) (fun g => by cases k.dual; exacts [ha.small g, by simpa using ha.small g⁻¹]) (at_places σ loc)
  filter_upwards [O, EF.Companions₂.eventually_deepLE_mods] with T O dp
  obtain ⟨s, hs⟩ := Blk.recip_surjective (primeUnit₂ : σ.v.Kˣ)
  have := isLocal (x.comp (plainDataHom _ D _))
  have := isLocal ((y.comp (toK _ D Empty _)).comp (plainDataHom _ D _))
  rwa [show (V'.ω σ).1 = V.ω σ by simp only [Val.ω_eq σ _ hs, δ, epow_eq, OrdinaryZero.ε_arg, cyc_p hs, one_zpow, Units.val_one, RingHom.map_one, one_mul]; rfl,
    tw R _ _ a _ _ _ _ (by rw [AlgHom.comp_assoc, toK_comp_dataP_eq]; exact fun _ m => le m) (by rw [AlgHom.comp_assoc, toK_comp_dataP_eq]; exact mt o₃ n₃) (V'.simple.rel.trans V'.le)
      (by rwa [map_dat, map_dat]) V.ch V'.ch V.sys V'.sys T dp.le]

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.Lw
