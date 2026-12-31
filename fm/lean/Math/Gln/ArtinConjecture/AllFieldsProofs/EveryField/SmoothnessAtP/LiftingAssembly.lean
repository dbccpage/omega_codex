import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SmoothnessAtP.GlobalCorrection
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SmoothnessAtP.TorsionPowerCharacter
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SmoothnessAtP.CharacteristicZeroQuotient
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SmoothnessAtP.CompleteSubringDescent
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Basic
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lifting.FlaggedSolutions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LiftingAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Function Gal
open scoped Classical Matrix ArtinAllFields.EF.RankInduction₂.Rep

section
variable {n : ℕ} {R R' : Type} [CommRing R] [CommRing R']

theorem iter_map (f : R →+* R') (t : Fin n → R) (a : Mat n R) (i : ℕ) :
    ((fun z => triangularAlgebraMul t a z)^[i] 1).map f = (fun z => triangularAlgebraMul (f ∘ t) (a.map f) z)^[i] 1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_orderMul, ih]

theorem iter_mem (t : Fin n → R) (y : Mat n R) (i : ℕ) :
    Ot.of t ((fun z => triangularAlgebraMul t (y - 1) z)^[i] 1) ∈ Algebra.adjoin R {Ot.of t y} := by
  induction i with
  | zero => simpa using (Algebra.adjoin R {Ot.of t y}).one_mem
  | succ i ih =>
    rw [Function.iterate_succ_apply', Ot.of_algebraMul]
    refine Subalgebra.mul_mem _ ?_ ih
    have : Ot.of t (y - 1) = Ot.of t y - 1 := by rw [map_sub, Ot.of_one]
    rw [this]
    exact Subalgebra.sub_mem _ (Algebra.subset_adjoin rfl) (Subalgebra.one_mem _)

theorem chart_mem (t : Fin n → R) (y : Mat n R) (η : Fin (n + 1) → R) :
    Ot.of t (1 + ∑ i, η i • (fun z => triangularAlgebraMul t (y - 1) z)^[i.1] 1) ∈ Algebra.adjoin R {Ot.of t y} := by
  rw [map_add, map_sum, Ot.of_one]
  exact Subalgebra.add_mem _ (Subalgebra.one_mem _) (Subalgebra.sum_mem _ fun i _ => by
    rw [map_smul]; exact Subalgebra.smul_mem _ (iter_mem t y i.1) _)
end

theorem chart_map {n : ℕ} {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (t : Fin n → R) (y : Mat n R) (η : Fin (n + 1) → R) :
    (1 + ∑ i, η i • (fun z => triangularAlgebraMul t (y - 1) z)^[i.1] 1).map f = 1 + ∑ i, f (η i) • (fun z => triangularAlgebraMul (f ∘ t) (y.map f - 1) z)^[i.1] 1 := by
  have h (i : ℕ) := iter_map f t (y - 1) i
  have hs : (y - 1).map f = y.map f - 1 := by rw [← RingHom.mapMatrix_apply, map_sub, map_one, RingHom.mapMatrix_apply]
  rw [hs] at h
  ext a b
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_sum, map_mul, ← h]
  congr 1
  rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

theorem liftMain {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S : D.K.Lev}
    (lev : D.IsLevel A.set S) (deep : S.IsDeep)
    (no : ∀ (B κ : Type) [CommRing B] [IsCNL B] [IsDomain B] [Field κ] [CharZero κ] [Algebra B κ] [IsFractionRing B κ],
      ((p : B) ∈ maximalIdeal B) →
      IsUnobstructedAtLevel S (Representation.trivial B D.K.K.toSubgroup κ))
    (𝔭 : Ideal (𝒰 O D.K n)) [𝔭.IsPrime] (m : sols O n S ≤ 𝔭) (hp : (p : 𝒰 O D.K n) ∉ 𝔭)
    (le : plainSolutionIdeal O (0 : Exp Empty n) D.K.G S ≤ (sols O n S).comap (plainToLadder O D n))
    (Λ R : Type) [CommRing Λ] [IsCNL Λ] [CommRing R] [Algebra Λ R] [Algebra Λ (𝒰 O D.K n ⧸ sols O n S)]
    (j : PlainUniversalRing O D Empty n ⧸ plainSolutionIdeal O (0 : Exp Empty n) D.K.G S →+* Λ) (f : R →+* 𝒰 O D.K n ⧸ sols O n S)
    (ε : FractionRing (𝒰 O D.K n ⧸ 𝔭) →+ R)
    (o : Surjective (algebraMap Λ (𝒰 O D.K n ⧸ sols O n S)))
    (c : ∀ a, algebraMap Λ (𝒰 O D.K n ⧸ sols O n S) (j a) = Ideal.quotientMap (sols O n S) (plainToLadder O D n).toRingHom le a)
    (sm : ArtinAllFields.EF.Smo.Small Λ (𝒰 O D.K n ⧸ 𝔭) f ((algebraMap (𝒰 O D.K n ⧸ 𝔭) (FractionRing (𝒰 O D.K n ⧸ 𝔭))).comp (Ideal.Quotient.factor m)) ε) :
    ∃ (s : 𝒰 O D.K n ⧸ sols O n S →+* R) (N : Submodule Λ R), N.FG ∧ (∀ u, s u ∈ N) ∧ (∀ u, f (s u) = u) ∧
      ∀ a, s (Ideal.quotientMap (sols O n S) (plainToLadder O D n).toRingHom le a) = algebraMap Λ R (j a) := by
  classical
  have _ : IsCNL (𝒰 O D.K n ⧸ 𝔭) := isCompleteNoetherianLocal_quotient_prime 𝔭 m
  have _ : CharZero (FractionRing (𝒰 O D.K n ⧸ 𝔭)) := charZero_fractionRing_quotient 𝔭 hp
  have noB := no (𝒰 O D.K n ⧸ 𝔭) (FractionRing (𝒰 O D.K n ⧸ 𝔭)) (prime_mem_maximalIdeal_quotient 𝔭)
  have oφ : Surjective (Ideal.Quotient.factor m) := fun x => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ y, rfl⟩
  let _ : Algebra O Λ := ((j.comp (Ideal.Quotient.mk _)).comp (algebraMap O (PlainUniversalRing O D Empty n))).toAlgebra
  let J : PlainUniversalRing O D Empty n →ₐ[O] Λ := { j.comp (Ideal.Quotient.mk _) with commutes' := fun _ => rfl }
  have hJ (x) : J x = j (Ideal.Quotient.mk _ x) := rfl
  have cJ (x) : algebraMap Λ (𝒰 O D.K n ⧸ sols O n S) (J x) = Ideal.Quotient.mk _ (plainToLadder O D n x) := (c _).trans (Ideal.quotientMap_mk ..)
  have lmk := IsLocalHom.of_surjective (Ideal.Quotient.mk (sols O n S)) Ideal.Quotient.mk_surjective
  have _ : IsLocalHom J := ⟨fun x u => (Ser.isLocalHom_ser (plainToLadder O D n)).1 x (lmk.1 _ (cJ x ▸ u.map _))⟩
  have hQ : IsPlainSolution 0 D.K.G Λ S ((uP O D Empty n).map J) :=
    ((Std.plainSolutionIdeal_le (D := D) (d := (0 : Exp Empty n)) ⟨isAssociativeExponents_zero, .inl rfl⟩) J).1 fun x hx => by
      rw [RingHom.mem_ker, hJ, Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]
  set Q := (uP O D Empty n).map J with hQdef
  have _ : Fact (sols O n S ≠ ⊤) := ⟨ne_top_of_le_ne_top (Ideal.IsPrime.ne_top ‹_›) m⟩
  let mkU : 𝒰 O D.K n →ₐ[O] 𝒰 O D.K n ⧸ sols O n S := Ideal.Quotient.mkₐ O _
  have hPu : IsSol S ((uS O D.K n).map mkU) := (sols_le_ker mkU).1 fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 hx
  set Pu := (uS O D.K n).map mkU with hPudef
  have hQU : Q.map (algebraMap Λ (𝒰 O D.K n ⧸ sols O n S)) = plain Pu Empty.elim := by
    have e1 : (uP O D Empty n).map (plainToLadder O D n) = plain (uS O D.K n) Empty.elim := Pl.map_hom (Pl.plain_mem RankInduction₂.Rep.universalSolution_coord_mem_maximalIdeal nofun)
    have e2 : Q.map (algebraMap Λ (𝒰 O D.K n ⧸ sols O n S)) = ((uP O D Empty n).map (plainToLadder O D n)).map mkU := by
      show Pl.map (fun x => algebraMap Λ _ (J x)) (uP O D Empty n) = Pl.map (fun x => mkU (plainToLadder O D n x)) (uP O D Empty n)
      congr 1; funext x; exact cJ x
    rw [e2, e1]
    have := Pl.plain_map mkU.toRingHom (uS O D.K n) (Empty.elim : Empty → 𝒰 O D.K n)
    rw [show (⇑mkU.toRingHom ∘ (Empty.elim : Empty → 𝒰 O D.K n)) = Empty.elim from funext nofun] at this
    exact this
  have _ := sm.isLocalHom
  have _ : IsLocalRing R := f.domain_isLocalRing
  let φ := algebraMap Λ R
  let t : Fin n → R := φ ∘ Q.t
  let Y : D.K.G → Mat n R := fun g => (Q.r g).map φ
  have fφ (a : Λ) : f (φ a) = algebraMap Λ (𝒰 O D.K n ⧸ sols O n S) a := sm.alg a
  have ft : f ∘ t = Pu.t := funext fun i => by
    show f (φ (Q.t i)) = Pu.t i
    rw [fφ]; exact congrArg (fun P : Pl D Empty n (𝒰 O D.K n ⧸ sols O n S) => P.t i) hQU
  have Ymul (g h : D.K.G) : Y (g * h) = triangularAlgebraMul t (Y g) (Y h) := by
    have e := hQ.mul_K le_rfl g h
    simp only [Pl.mul, dmul_zero_exp_eq_omul] at e
    show (Q.r ↑(g * h)).map φ = _
    rw [e, map_orderMul]
  have Yunr (g) (hg : g ∈ inertiaOff D.K.G S.set) : Y g = 1 := by
    show (Q.r g).map φ = 1
    rw [hQ.unr g hg, Matrix.map_one (f := φ) (map_zero φ) (map_one φ)]
  have Ycont (i k) : IsCont Λ fun g : D.K.G => Y g i k := (hQ.cont_K le_rfl i k).map (Algebra.linearMap Λ R)
  have Ychart (v : D.K.Prime) (hv : v ∈ S.primes) (hw : ¬ Wild v) :
      Ot.of t (Y (tau v)) ∈ Algebra.adjoin R {Ot.of t (Y (frob v))} := by
    have e := hQ.chart ⟨v, hw⟩
    simp only [Pl.mul, dmul_zero_exp_eq_omul] at e
    have e' : Y (tau v) = 1 + ∑ i, φ (Q.η ⟨v, hw⟩ i) • (fun z => triangularAlgebraMul t (Y (frob v) - 1) z)^[i.1] 1 := by
      show (Q.r (tau v)).map φ = _
      rw [e, chart_map]
    rw [e']; exact chart_mem t _ _
  have xy (g : D.K.G) : (Pu.x g).y = (Y g).map f := by
    have e : (Q.r g).map (algebraMap Λ _) = if h : (g : 𝔾 p) ∈ D.K.G then (Pu.x ⟨g, h⟩).y else 1 :=
      congrArg (fun P => Pl.r P (g : 𝔾 p)) hQU
    rw [dif_pos g.2] at e
    refine e.symm.trans ?_
    show _ = ((Q.r g).map φ).map f
    rw [Matrix.map_map]; congr 1; funext a; exact (fφ a).symm
  obtain ⟨x, xmul, xone, xunr, xY, xf, xcont⟩ := glob deep (prime_mem_maximalIdeal_quotient 𝔭) noB f (Ideal.Quotient.factor m) oφ ε o sm t Y Ymul Yunr Ycont Ychart
    Pu.x (fun g h => by rw [ft]; exact hPu.rep.mul g h) hPu.rep.one hPu.unr hPu.rep.cont xy
  have memU (a : SCo D.K n) : Pu.co a ∈ maximalIdeal (𝒰 O D.K n ⧸ sols O n S) := by
    rw [hPudef, RankInduction₂.Rep.sol_co_map, uS, RankInduction₂.Rep.sol_co_of]
    exact map_nonunit (Ideal.Quotient.mk (sols O n S)) _ (Ser.X_mem a)
  have uPu (v : WildPrime D.K) : IsUnit (TriangularMonoid.of Pu.t (Pu.j v)) := JetLifting.unit_of_res (JetLifting.res_iff.2 fun a => memU (.j v a))
  let jR (v : WildPrime D.K) : El n R := ⟨(Q.j v).y.map φ, fun i => surjInv sm.onto ((Pu.j v).e i)⟩
  have jf (v : WildPrime D.K) : (jR v).map f = Pu.j v := by
    refine El.ext ?_ (funext fun i => surjInv_eq sm.onto _)
    have e : (Q.j v).y.map (algebraMap Λ _) = (Pu.j v).y := congrArg (fun P : Pl D Empty n (𝒰 O D.K n ⧸ sols O n S) => (P.j v).y) hQU
    show ((Q.j v).y.map φ).map f = _
    rw [Matrix.map_map, ← e]; congr 1; funext a; exact fφ a
  have uj (v : WildPrime D.K) : IsUnit (TriangularMonoid.of t (jR v)) := isUnit_of_map f (by rw [jf, ft]; exact uPu v)
  have xx (g : D.K.G) : TriangularMonoid.of t (x g) * TriangularMonoid.of t (x g⁻¹) = 1 ∧ TriangularMonoid.of t (x g⁻¹) * TriangularMonoid.of t (x g) = 1 := by
    rw [← TriangularMonoid.of_groupMul, ← TriangularMonoid.of_groupMul, ← xmul, ← xmul, mul_inv_cancel, inv_mul_cancel, xone]; exact ⟨rfl, rfl⟩
  let X' (g : D.K.G) : (TriangularMonoid t)ˣ := ⟨TriangularMonoid.of t (x g), TriangularMonoid.of t (x g⁻¹), (xx g).1, (xx g).2⟩
  have X'mul (g h : D.K.G) : X' (g * h) = X' g * X' h := Units.ext (by show TriangularMonoid.of t (x (g * h)) = TriangularMonoid.of t (groupLaw₂ t (x g) (x h)); rw [xmul])
  let cU (v : WildPrime D.K) (g : Dec v.1) : (TriangularMonoid t)ˣ := (uj v).unit⁻¹ * X' g * (uj v).unit
  let cR (v : WildPrime D.K) (g : Dec v.1) : El n R := (cU v g : TriangularMonoid t)
  have X'one : X' 1 = 1 := Units.ext (by show TriangularMonoid.of t (x 1) = 1; rw [xone]; rfl)
  have cUmul (v : WildPrime D.K) (g h : Dec v.1) : cU v (g * h) = cU v g * cU v h := by
    simp only [cU, Subgroup.coe_mul, X'mul]; group
  have cRmul (v : WildPrime D.K) (g h : Dec v.1) : cR v (g * h) = groupLaw₂ t (cR v g) (cR v h) := congrArg Units.val (cUmul v g h)
  have cRone (v : WildPrime D.K) : cR v 1 = 1 := by
    show ((cU v 1 : (TriangularMonoid t)ˣ) : TriangularMonoid t) = 1
    simp only [cU, OneMemClass.coe_one, X'one, mul_one, inv_mul_cancel, Units.val_one]
  have cRfr (v : WildPrime D.K) (g : Dec v.1) : groupLaw₂ t (x g) (jR v) = groupLaw₂ t (jR v) (cR v g) := by
    have : X' g * (uj v).unit = (uj v).unit * cU v g := by simp only [cU]; group
    exact congrArg Units.val this
  let yH : TriangularMonoid t →* Ot t := ⟨⟨fun g => Ot.of t g.y, rfl⟩, fun _ _ => rfl⟩
  have cRy (v : WildPrime D.K) (g : Dec v.1) : (cR v g).y = (Q.c v g).y.map φ := by
    have e := hQ.frame v g
    simp only [Pl.mul, dmul_zero_exp_eq_omul] at e
    have e' : triangularAlgebraMul t (Y g) (jR v).y = triangularAlgebraMul t (jR v).y ((Q.c v g).y.map φ) := by
      show triangularAlgebraMul t ((Q.r _).map φ) ((Q.j v).y.map φ) = triangularAlgebraMul t ((Q.j v).y.map φ) ((Q.c v g).y.map φ)
      rw [← map_orderMul, ← map_orderMul, e]
    have e2 := congrArg El.y (cRfr v g)
    simp only [groupMul_y_eq_algebraMul, xY] at e2
    have u : IsUnit (Ot.of t (jR v).y) := (uj v).map yH
    exact u.mul_left_cancel (show Ot.of t (jR v).y * Ot.of t (cR v g).y = Ot.of t (jR v).y * Ot.of t ((Q.c v g).y.map φ) from
      (e2.symm.trans e'))
  have cRf (v : WildPrime D.K) (g : Dec v.1) : (cR v g).map f = Pu.c v g := by
    have e := congrArg (El.map f) (cRfr v g)
    rw [map_groupMul, map_groupMul, ft, xf, jf] at e
    rw [hPu.frame v g] at e
    exact ((uPu v).mul_left_cancel (show TriangularMonoid.of Pu.t (Pu.j v) * TriangularMonoid.of Pu.t (Pu.c v g) = TriangularMonoid.of Pu.t (Pu.j v) * TriangularMonoid.of Pu.t ((cR v g).map f) from e)).symm
  have xco (a) : IsCont Λ fun g : D.K.G => co (x g) a := by
    rcases a with ⟨i, k⟩ | i
    · exact (Ycont i k).congr fun g => by show Y g i k = (x g).y i k; rw [xY]
    · exact xcont (.e i)
  have cRco (v : WildPrime D.K) (a) : IsCont Λ fun g : Dec v.1 => co (cR v g) a := by
    have h1 (b) : IsCont Λ fun g : Dec v.1 => co (x g) b := (xco b).comp continuous_subtype_val
    exact isCont_coordinate_groupMul (t := fun _ => t) (fun _ => IsCont.const _) (isCont_coordinate_groupMul (t := fun _ => t) (fun _ => IsCont.const _)
      (fun _ => IsCont.const _) h1) (fun _ => IsCont.const _) a
  let PR : Sol D.K n R := ⟨⟨⟨φ Q.w, fun v g i => φ (Q.δ v g i)⟩, t, cR⟩, x, fun v i => φ (Q.η v i), jR⟩
  have hPRf : PR.map f = Pu := by
    refine Sol.ext ?_ ?_ ft (funext fun v => funext fun g => cRf v g) (funext xf) ?_ (funext jf)
    · show f (φ Q.w) = Pu.w
      rw [fφ]; exact congrArg (fun P : Pl D Empty n (𝒰 O D.K n ⧸ sols O n S) => P.w) hQU
    · funext v g i
      show f (φ (Q.δ v g i)) = Pu.δ v g i
      rw [fφ]; exact congrArg (fun P : Pl D Empty n (𝒰 O D.K n ⧸ sols O n S) => P.δ v g i) hQU
    · funext v i
      show f (φ (Q.η v i)) = Pu.η v i
      rw [fφ]; exact congrArg (fun P : Pl D Empty n (𝒰 O D.K n ⧸ sols O n S) => P.η v i) hQU
  have fR (a : SCo D.K n) : f (PR.co a) = Pu.co a := by rw [← RankInduction₂.Rep.sol_co_map, hPRf]
  have cRco2 := cRco
  choose Nx fgx memx _ using xco
  choose Nc forgetConfiguration memc _ using cRco
  let N₀ : Submodule Λ R :=
    Submodule.span Λ ({1} ∪ Set.range fun vb : WildPrime D.K × ((Fin (n + 1) × Fin (n + 1)) ⊕ Fin n) => co (jR vb.1) vb.2) ⊔
      (⨆ b, Nx b) ⊔ ⨆ vb : WildPrime D.K × ((Fin (n + 1) × Fin (n + 1)) ⊕ Fin n), Nc vb.1 vb.2
  have fgN₀ : N₀.FG := ((Submodule.fg_span ((Set.finite_singleton _).union (Set.finite_range _))).sup
    (Submodule.fg_iSup _ fgx)).sup (Submodule.fg_iSup _ fun vb => forgetConfiguration vb.1 vb.2)
  have one_mem : (1 : R) ∈ N₀ := Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span (.inl rfl)))
  have φmem (r : Λ) : φ r ∈ N₀ := by rw [Algebra.algebraMap_eq_smul_one]; exact N₀.smul_mem r one_mem
  have onemat (i k : Fin (n + 1)) : (1 : Mat n R) i k ∈ N₀ := by
    rw [Matrix.one_apply]; split_ifs; exacts [one_mem, N₀.zero_mem]
  have vmem (g : El n R) (hco : ∀ b, co g b ∈ N₀) (a : ElementCoordinate n) : a.val g ∈ N₀ := by
    cases a with
    | y i k => exact N₀.sub_mem (hco (.inl (i, k))) (onemat i k)
    | e j => exact hco (.inr j)
  have mem (a : SCo D.K n) : PR.co a ∈ N₀ := by
    rcases a with ((_ | ⟨v, g, i⟩) | j | ⟨v, g, a⟩) | ⟨g, a⟩ | ⟨v, i⟩ | ⟨v, a⟩
    · exact φmem _
    · exact N₀.sub_mem (φmem _) one_mem
    · exact φmem _
    · exact vmem _ (fun b => Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (v, b) (memc v b g))) a
    · exact vmem _ (fun b => Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem b (memx b g)))) a
    · exact φmem _
    · exact vmem _ (fun b => Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span (.inr ⟨(v, b), rfl⟩)))) a
  obtain ⟨C, finC, isCompleteNoetherianLocal_C, locC, unitC, memC⟩ := sm.exists_sub o fgN₀
  let PC : Sol D.K n C := Sol.of fun a => if h : PR.co a ∈ C then ⟨PR.co a, h⟩ else 0
  have hPC : PC.map C.val = PR := by
    rw [← RankInduction₂.Rep.sol_of_co (PC.map _), ← RankInduction₂.Rep.sol_of_co PR]; congr 1; funext a
    rw [RankInduction₂.Rep.sol_co_map, RankInduction₂.Rep.sol_co_of, dif_pos (memC _ (mem a))]; rfl
  have hp𝒰 : (p : 𝒰 O D.K n) ∈ maximalIdeal _ := Ser.mem_max_iff.2 (by simpa using IsScal.p_mem (p := p) (O := O))
  have pU : (p : 𝒰 O D.K n ⧸ sols O n S) ∈ maximalIdeal _ := by
    simpa using map_nonunit (Ideal.Quotient.mk (sols O n S)) _ hp𝒰
  have pC : (p : C) ∈ maximalIdeal C := fun u => pU (by simpa using (u.map C.val).map f)
  have hsol : IsSol S PC := isSol_desc sm C pC Pu hPu PC PR hPC hPRf
    (fun v g h i => by show φ _ = φ _ * φ _; rw [hQ.δ_mul, map_mul])
    (fun v i => (hQ.δ_cont v i).map (Algebra.linearMap Λ R))
    (fun v g i hg => by show φ _ = 1; rw [hQ.δ_tors v g i hg, map_one])
    cRmul cRone cRco2 (fun _ => IsCont.const _) xmul xone xcont xunr
    (fun v => by
      have e := hQ.chart v
      simp only [Pl.mul, dmul_zero_exp_eq_omul] at e
      show (x (tau v.1)).y = 1 + orderPolyShift t (fun i => φ (Q.η v i)) (x (frob v.1)).y
      rw [xY, xY]
      show (Q.r (tau v.1)).map φ = 1 + orderPolyShift t (fun i => φ (Q.η v i)) ((Q.r (frob v.1)).map φ)
      rw [e, chart_map]
      simp only [orderPolyShift, iter_opow]
      rfl)
    (fun v hv => funext fun i => by show φ _ = 0; rw [hQ.η_zero v hv]; simp)
    cRfr
  have hplain : plain PR Empty.elim = Q.map φ := by
    refine Pl.ext rfl rfl rfl (funext fun v => funext fun g => ?_) (funext fun g => ?_) rfl (funext fun v => ?_) (funext nofun) (funext fun g => ?_)
    · refine El.ext (cRy v g) ?_
      show (0 : Fin n → R) = φ ∘ (Q.c v g).e
      rw [hQ.c_e v g]; funext i; simp
    · rw [show (Q.map φ).x g = (Q.x g).map φ from rfl, hQ.x g]
      exact El.ext (xY g) (by funext i; show (0 : R) = φ 0; rw [map_zero])
    · show (⟨(jR v).y, 0⟩ : El n R) = (Q.j v).map φ
      refine El.ext rfl ?_
      show (0 : Fin n → R) = φ ∘ (Q.j v).e
      rw [hQ.j_e v]; funext i; simp
    · show (if h : g ∈ D.K.G then (x ⟨g, h⟩).y else 1) = (Q.r g).map φ
      split_ifs with h
      · exact xY ⟨g, h⟩
      · rw [hQ.junk g (.inl h), Matrix.map_one (f := φ) (map_zero φ) (map_one φ)]
  let _ : Algebra O C := ((algebraMap Λ C).comp (algebraMap O Λ)).toAlgebra
  have _ := AnalyticLocalRing.loc (O := O) (B := PlainUniversalRing O D Empty n)
  have _ := AnalyticLocalRing.loc (O := O) (B := 𝒰 O D.K n)
  have _ : IsLocalHom (algebraMap O Λ) := ⟨fun a h => isUnit_of_map_unit (algebraMap O (PlainUniversalRing O D Empty n)) a (isUnit_of_map_unit J _ h)⟩
  have _ : IsLocalHom (algebraMap O C) := ⟨fun a h => isUnit_of_map_unit (algebraMap O Λ) a (isUnit_of_map_unit (algebraMap Λ C) _ h)⟩
  have _ : IsLocalHom (algebraMap O (𝒰 O D.K n ⧸ sols O n S)) :=
    ⟨fun a h => isUnit_of_map_unit (algebraMap O (𝒰 O D.K n)) a (isUnit_of_map_unit (Ideal.Quotient.mk (sols O n S)) _ h)⟩
  have _ : AnalyticLocalRing O C := AnalyticLocalRing.of_isCNL
  have _ : AnalyticLocalRing O (𝒰 O D.K n ⧸ sols O n S) := AnalyticLocalRing.of_isCNL
  have valPC (a) : C.val (PC.co a) = PR.co a := by rw [← RankInduction₂.Rep.sol_co_map, hPC]
  have memC' (a) : PC.co a ∈ maximalIdeal C := fun u => memU a (by rw [← fR a, ← valPC a]; exact (u.map C.val).map f)
  let F : 𝒰 O D.K n →ₐ[O] C := PC.hom O
  have FX (i) : F (Ser.X O i) = PC.co i := Ser.ev_X memC' i
  have _ : IsLocalHom F := (Ser.isLocalHom_iff F).2 fun i => by rw [FX]; exact memC' i
  have hker : sols O n S ≤ RingHom.ker F := (sols_le_ker F).2 (by rw [Sol.map_hom memC']; exact hsol)
  let sC : (𝒰 O D.K n ⧸ sols O n S) →+* C := Ideal.Quotient.lift _ F.toRingHom fun a h => hker h
  refine ⟨C.val.toRingHom.comp sC, (⊤ : Submodule Λ C).map C.val.toLinearMap, (Module.Finite.fg_top).map _,
    fun u => ⟨sC u, trivial, rfl⟩, fun u => ?_, fun a => ?_⟩
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective u
    let Ff : 𝒰 O D.K n →ₐ[O] 𝒰 O D.K n ⧸ sols O n S :=
      { toRingHom := (f.comp C.val.toRingHom).comp F.toRingHom
        commutes' := fun o => by
          show f (C.val (F (algebraMap O _ o))) = _
          rw [F.commutes]
          show f (φ (J (algebraMap O (PlainUniversalRing O D Empty n) o))) = _
          rw [fφ, cJ, AlgHom.commutes]; rfl }
    have _ : IsLocalHom Ff := (Ser.isLocalHom_iff Ff).2 fun i => by
      show f (C.val (F (Ser.X O i))) ∈ _
      rw [FX, valPC, fR]; exact memU i
    have e := Ser.hom_ext Ff mkU fun i => by
      show f (C.val (F (Ser.X O i))) = mkU (Ser.X O i)
      rw [FX, valPC, fR, hPudef, RankInduction₂.Rep.sol_co_map, uS, RankInduction₂.Rep.sol_co_of]
    exact DFunLike.congr_fun e y
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
    show C.val (F (plainToLadder O D n y)) = φ (J y)
    let G2 : PlainUniversalRing O D Empty n →ₐ[O] C := { toRingHom := (algebraMap Λ C).comp J.toRingHom, commutes' := fun o => rfl }
    have _ : IsLocalHom (F.comp (plainToLadder O D n)) := RankInduction₂.Rep.local_comp F (plainToLadder O D n)
    have pF : Pl.map F (plain (uS O D.K n) Empty.elim) = plain PC Empty.elim := by
      have := Pl.plain_map F.toRingHom (uS O D.K n) (Empty.elim : Empty → 𝒰 O D.K n)
      rw [show (⇑F.toRingHom ∘ (Empty.elim : Empty → 𝒰 O D.K n)) = Empty.elim from funext nofun] at this
      exact this.trans (congrArg (plain · Empty.elim) (Sol.map_hom memC'))
    have pC (i) : (plain PC Empty.elim).co i = algebraMap Λ C (Q.co i) := Subtype.val_injective <| by
      have e1 := congrArg (fun P : Pl D Empty n R => P.co i) hplain
      have e2 := Pl.plain_map C.val.toRingHom PC (Empty.elim : Empty → C)
      rw [show (⇑C.val.toRingHom ∘ (Empty.elim : Empty → C)) = Empty.elim from funext nofun] at e2
      have e3 := congrArg (fun P : Pl D Empty n R => P.co i) e2
      simp only [Pl.co_map] at e1 e3
      rw [show (PC.map C.val.toRingHom) = PR from hPC] at e3
      exact e3.trans e1
    have e := Ser.hom_ext (F.comp (plainToLadder O D n)) G2 fun i => by
      have t1 : plainToLadder O D n (Ser.X O i) = (plain (uS O D.K n) Empty.elim).co i := Ser.ev_X (Pl.plain_mem RankInduction₂.Rep.universalSolution_coord_mem_maximalIdeal nofun) i
      have t2 : Q.co i = J (Ser.X O i) := by rw [hQdef, Pl.co_map, uP, Pl.co_of]
      show F (plainToLadder O D n (Ser.X O i)) = algebraMap Λ C (J (Ser.X O i))
      rw [t1, ← Pl.co_map, pF, pC, t2]
    exact congrArg C.val (DFunLike.congr_fun e y)

end ArtinAllFieldsProofs.LiftingAtP
