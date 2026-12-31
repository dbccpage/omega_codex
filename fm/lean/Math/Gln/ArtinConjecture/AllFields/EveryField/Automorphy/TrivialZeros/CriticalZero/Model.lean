import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.CriticalZero.FlatOrder
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.CriticalZero.UnipotentTwists
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.CriticalZero.MeasureSystem
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.OrdinaryZero.Characters
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.ProductFormula.EulerNormRelation
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Main
import Gln.ArtinConjecture.AllFields.EveryField.Companions.LocalTorus
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.SenTheory.Circle
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.CompressionModel
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open scoped Classical MC An
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {O Λ : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] {u : DistinguishedWildPrimes D}
  [CommRing Λ] [IsCNL Λ] [PComplete p Λ]

theorem has_mu (u : D.B.PrimesAboveP D.K.K) : ∃ ζ : u.K, IsPrimitiveRoot ζ p := by
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) p
  refine ⟨⟨ζ, (InfiniteGalois.fixedField_fixingSubgroup u.K).le fun s => ?_⟩, IsPrimitiveRoot.coe_submonoidClass_iff.1 h⟩
  obtain ⟨c, e⟩ := (dvd_pow_self _ D.a_pos.ne').trans (D.K_mu (D.B.dec u.emb s) (D.B.loc D.K.K u.emb s).2)
  rw [D.B.eps_dec, sub_eq_iff_eq_add] at e
  refine (cyclotomicCharacter.spec p (n := 1) s.1.toRingEquiv ζ (by simpa using h.1)).trans ?_
  rw [e, map_add, map_mul, map_natCast, (ZMod.natCast_eq_zero_iff _ _).2 (by simp), zero_mul, zero_add, map_one,
    ZMod.val_one'' (by simp [(Fact.out : p.Prime).ne_one]), pow_one]

section
variable {U : Type} [CommRing U] [Algebra O U] [Algebra O C] {N : Num O C} {R : ArtinLocalAlgebra N.E.κ} {x : Tay N.E U R} {J : Ideal U} {w : U} {m : ℕ} (M : Order x J w m)
instance : Algebra N.E.Λ M.Λ := M.i₃
instance : IsScalarTower O N.E.Λ M.Λ := M.i₅
instance : Module.Finite N.E.Λ M.Λ := M.i₆
instance : IsLocalHom M.e.toRingHom := M.loc
theorem Order.free {E : Scal O} {R} {x : Tay E U R} (M : Order x J w m) (h : IsDedekindDomain E.Λ) : Module.Free E.Λ M.Λ := free_of h
end

theorem Order.e_w {U : Type} [CommRing U] [Algebra O U] {E : Scal O} {R} {x : Tay E U R} {J w m} (M : Order x J w m) : M.e (M.y w) = 0 := by_contra fun h =>
  ((M.unit.2 h).pow (m + 1)).ne_zero (by simpa [Algebra.smul_def, pow_succ] using (M.flat _).2 ⟨1, rfl⟩)

section
variable {k : Kind O D} (σ : Site k u)

theorem place_mem : D.B.place σ.v.emb ∈ D.V := by
  obtain ⟨γ, e, -⟩ := σ.conj
  have : _ ∈ D.V := u.2
  rw [← e, ← inv_inv γ.1, ← D.B.place_mul] at this
  simpa [D.place_mem_V, D.sgn_F _ (D.K_le_F γ.2)] using this

theorem exists_chr [Algebra O Λ] (y : PlainUniversalRingEmpty O D (2 * D.b) →ₐ[O] Λ) [IsLocalHom y] (sol : plainSolutionIdeal O 0 D.K.G S ≤ RingHom.ker y)
    (rel : relWt O _ (RankInduction₂.blk D 0) ≤ RingHom.ker (y.comp (plainDataHom O D _))) (i) :
      (∀ w, y (σ.chr i (L.art _ (recip w))) = y (σ.chr i (weilToGalois w))) ∧ ∀ c : Λ →+* Λ, ∃ η : σ.𝒯.G →* Λˣ,
      (∀ s, IsUnit (y (σ.chr i s)) ∧ η (σ.𝒯.π s) * y (σ.chr i s) = c (y (σ.chr i s))) ∧ ∀ z : σ.v.Kˣ, ‖z.val‖ = 1 → η (σ.𝒯.S.π z) = 1 := by
  have pl := (Std.plainSolutionIdeal_le ⟨⟨(·.elim), (·.elim), (·.elim)⟩, .inl rfl⟩ y).1 sol
  have sm (s) : y (σ.chr i s) - 1 ∈ maximalIdeal Λ := Pl.uP_mem y (.inl (.loc (.par (.δ u _ i))))
  have un (s) : IsUnit (y (σ.chr i s)) := by_contra fun h => sub_mem (show _ ∈ maximalIdeal Λ from h) (sm s) (by simp)
  have mul (s t) : y (σ.chr i (s * t)) = y (σ.chr i s) * y (σ.chr i t) := by
    unfold Site.chr; split_ifs
    · rw [mul_inv_rev, map_mul σ.e]; exact (pl.δ_mul u _ _ i).trans (mul_comm _ _)
    · rw [map_mul σ.e]; exact pl.δ_mul u _ _ i
  have wt (s : L.Blk.weil σ.v.K) (z : L.Blk.deg s.1 = 0) : y (σ.chr i (weilToGalois s)) = padicIntHom p Λ ↑(MC.fixingCyclotomicCharacter (weilToGalois s) ^ (-D.h i)) := by
    have := (RingHom.sub_mem_ker_iff _).1 (rel (Ideal.subset_span ⟨u, OrdinaryZero.arg σ (weilToGalois s), i, OrdinaryZero.sgn k (-D.h i),
      (if_pos ⟨u.2, by omega, by have := OrdinaryZero.N_def (D := D); omega⟩).trans (by rw [σ.side, OrdinaryZero.sgn, OrdinaryZero.h_def]; split_ifs <;> simp), OrdinaryZero.arg_mem σ _ ((L.Blk.exists_weil_iff _ 0).1 ⟨s.1, rfl, z⟩), rfl⟩))
    rw [epow, OrdinaryZero.ε_arg, AlgHom.commutes, AlgHom.comp_apply, OrdinaryZero.data_δ] at this
    exact this.trans (RingHom.congr_fun (padicIntHom_unique ((algebraMap O Λ).comp (padicIntHom p O))) _)
  obtain ⟨δ, e⟩ : ∃ δ : σ.𝒯.G →* Λˣ, ∀ s, δ (σ.𝒯.π s) = y (σ.chr i s) :=
    σ.𝒯.exists_desc (has_mu σ.v) ⟨⟨fun s => y (σ.chr i s), (un 1).mul_eq_left.1 (by rw [← mul, mul_one])⟩, mul⟩
      ((pl.δ_cont u i).comp (σ.e.continuous.comp (continuous_inv.if_const _ continuous_id))) sm wt
  refine ⟨fun w => by rw [← e, ← e, ← L.Blk.onUnits_recip]; rfl, fun c => ?_⟩
  refine ⟨(Units.map c.toMonoidHom).comp δ * δ⁻¹, fun s => ⟨un s, by simp [← e]⟩, L.Blk.recip_surjective.forall.2 fun w h => mul_inv_eq_one.2 (Units.ext ?_)⟩
  change c (δ _) = _
  rw [σ.𝒯.π_recip, e, wt w ((L.Blk.Sen.norm_recip_eq_one w).1 h)]
  exact RingHom.congr_fun (padicIntHom_unique (c.comp (padicIntHom p Λ))) _

theorem twistedWeights_zero : twistedWeights₂ D (2 * D.b) 0 = D.h := funext fun i => by simp [twistedWeights₂]

theorem collides [Algebra O C] {N : Num O C} {B : Bases O A} {P : Pt S N B} {i b} (c : Test σ P i b) (fst : c.first) (hb : An.bound D.h ≤ b) (hb' : ∀ j, D.h j ≤ b)
    [Algebra (L.Loc.Z2 p) Λ] {𝒯 : An.Torus σ.v.K} {x : An.BanachAlgebraPoint p Λ C} {δ : _ → Λ} (e : ∀ s, x.baseRingHom₂ (δ s) = algebraMap C _ (P.a (σ.chr i s)))
    {χ : L.Chars 𝒯.G C} (h : χ.comp 𝒯.S.π = c.γ.χ.comp σ.𝒯.S.π) : 𝒯.Collides k.t D.h (D.h i.rev) δ x χ := by
  obtain ⟨j, hj, ce⟩ := c.centre
  obtain rfl := hj fst
  have mv := c.moving
  rw [if_pos fst] at mv
  refine ⟨c.m, fun t m => hb.trans (c.rigid t m), fun t m j => by linarith [hb' j, mv t (by revert m; cases k.t <;> simp [L.cmType])], fun w => ?_⟩
  rw [e, show χ (𝒯.S.π _) = c.γ.χ (σ.𝒯.S.π (recip w)) from DFunLike.congr_fun h _, σ.𝒯.π_recip, Algebra.smul_def, ← RingHom.map_mul, ce, if_pos fst, mul_one,
    IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C, ← IsScalarTower.algebraMap_apply ℂ_[p] C,
    show D.h j.rev = -D.h j by have : j.1 < 2 * D.b + 1 := j.2; have := OrdinaryZero.N_def (D := D); rw [OrdinaryZero.h_def, OrdinaryZero.h_def, ← mul_neg, Fin.val_rev]; congr 1; omega]
  rfl

theorem det_eq_prod_character_artin [Algebra O Λ] {z : PlainUniversalRingEmpty O D (2 * D.b) →ₐ[O] Λ} [IsLocalHom z] {𝔠} (l : conditionSolutionIdeal O 0 D.K.G 𝔠 S ≤ RingHom.ker z) {ρ : MatRep D.K.G (Fin (2 * D.b + 1)) Λ}
    (h : ∀ g, ρ g = k.rep ((uP O D Empty _).map z).mat g) {ω : Λ} (e : algebraMap Λ _ ω = Companions₂.determinantAtP σ.v ρ) : ω = ∏ i, z (σ.chr i (L.art _ primeUnit₂)) := by
  have c (a : Λ) : MC.𝕆.coeff 0 (algebraMap Λ (MC.𝕆 Λ) a) = a := (MC.𝕆.coeff_of 0 (.C a)).trans (by simp)
  rw [← c ω, e, Companions₂.determinantAtP, c]
  exact (congrArg Matrix.det (h _)).trans (OrdinaryZero.det_rep σ _ l)
end

open Pat (OO)
variable {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [MC.Ints p W] [MC.Fits p W] [Algebra (OO W) C] {𝔨 : MC.GlobalChoices₂ D.B}
  {X : Rat.Ctx W A} {𝔬 : MC.FieldChoices 𝔨 X.𝔱.𝔫}

omit [PComplete p Λ] in
theorem meas_eq {n T} {𝔷 : MC.OperatorMeasure X.𝔱.𝔫} {θ : _ → Λ} {Θ} (sys : 𝔷.IsSys (X.𝔱.fr n S) θ Θ) (l : 𝔷.X ⊔ S ≤ T) (c) : meas (Θ T) c = θ (X.letter n S 𝔷 T c) := by
  have h := Classical.epsilon_spec (MC.ThetaCoefficientIndex.exists_terms D.fixed_K ⟨T, c.1, c.2.1, 0⟩)
  rw [Rat.Ctx.letter]
  refine sys ⟨T, c.1, c.2.1, c.2.2⟩ _ l ?_
  exact ⟨h.stages, fun _ => rfl, h.mem⟩

theorem meas_order {E : Scal (OO W)} {R : ArtinLocalAlgebra E.κ} {n} {x : Tay E (PlainUniversalRingEmpty (OO W) D n) R} {J w m} (M : Order x J w m) {𝔷 : MC.OperatorMeasure X.𝔱.𝔫} {θ : _ → M.Λ} {val : X.Ops n S → M.Q} {Θ T}
    (sys : 𝔷.IsSys (X.𝔱.fr n S) θ Θ) {d a : M.Λ} (h : ∀ T, algebraMap M.Λ M.Q (θ T) = d • val T) (l : 𝔷.X ⊔ S ≤ T) {s : ℕ} (e : a * d = s) :
    M.out ∘ meas (a • Θ T) = s • (M.o ∘ val ∘ X.letter n S 𝔷 T) ∧
      ∀ μ, (∀ c, R.r (M.o (val (X.letter n S 𝔷 T c))) = algebraMap E.Λ _ (meas μ c)) → MC.measureRingMap M.e.toRingHom (a • Θ T) = s • μ := by
  have (c : _) : M.o (algebraMap M.Λ _ (meas (a • Θ T) c)) = s • M.o (val (X.letter n S 𝔷 T c)) := by
    rw [meas, co_smul, ← meas, meas_eq sys l, map_mul, h, ← Algebra.smul_def, smul_smul, e, Nat.cast_smul_eq_nsmul, map_nsmul]
  refine ⟨funext this, fun μ k => TrivialZeroProductFormula.meas_inj (funext fun c => FaithfulSMul.algebraMap_injective _ E.κ ?_)⟩
  rw [TrivialZeroProductFormula.meas_amap_eq_comp]
  refine (M.res _).symm.trans ?_
  rw [this, map_nsmul, k, meas, meas, co_nsmul, map_mul, map_natCast, nsmul_eq_mul]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1600000 in
theorem model {ζ : OrdinaryEigenvalueData X.𝔜} (H : Real C X 𝔬 ζ.toKind) {σ : Site ζ.toKind u} {N : Num (OO W) C} {P : Pt S N X.B} (dp : S.IsDeep) {i b} (hi : i ≠ Fin.last _)
    (hb : An.bound D.h ≤ b) (hb' : ∀ j, D.h j ≤ b) {c : Test σ P i b} (Z : Centre ζ (𝔬.M σ.v) c 0 (P.a.comp (toK _ D Empty _))) {R} {x : Tay N.E _ R}
    (pt : x.pt = P.a.comp (toK _ D Empty _)) (loc : IsLocalHom x.pt) {𝔠} (flag : conditionSolutionIdeal _ 0 D.K.G 𝔠 S ≤ x.prime) {J m} (M : Order x J (uP _ D Empty _).w m) (sol : plainSolutionIdeal _ 0 D.K.G S ≤ J)
    {val} (comp : Rat.IsComp X.𝔱 _ 0 S (X.Z _ S) ((algebraMap M.Λ M.Q).comp (M.y.comp (plainDataHom _ D _)).toRingHom) val) {η : σ.𝒯.G →* R}
    (hη : ∀ s, η (σ.𝒯.π s) * x.f (σ.chr i s) = algebraMap N.E.Λ R (x.pt (σ.chr i s))) {θ : ∀ T : D.K.Lev, Meas R T.LevelClassGroup}
    (eθ : ∀ T, (ζ.X ⊔ S).DeepLE T → Rat.Prim ζ.toKind T → M.o ∘ val ∘ X.letter _ S (Companions₂.zetaOfOperator 𝔬 ζ.dual) T = θ T)
    (eZ : ∀ T, (ζ.X ⊔ S).DeepLE T → ∀ c, R.r (M.o (val (X.letter _ S (Companions₂.zetaOfOperator 𝔬 ζ.dual) T c))) = (meas (Z.Θ T) c).1) : Nonempty (Z.Model η θ) := by
  obtain ⟨-, ded, dv⟩ := integers_flat_isDedekindDomain N.Λ (OO W)
  have : Module.Free N.E.Λ M.Λ := M.free ded
  have ly := M.y_loc loc
  have : PComplete p M.Λ := .of_mem (maximalIdeal _) fun u => PComplete.mem_maximalIdeal p N.Λ (map_natCast M.e.toRingHom p ▸ u.map M.e.toRingHom)
  let := Z.alg
  let := ((algebraMap N.E.Λ M.Λ).comp Z.alg.algebraMap).toAlgebra
  obtain ⟨big⟩ := H.big
  let g := (M.y.comp (plainDataHom (OO W) D (2 * D.b))).toRingHom
  have : IsLocalHom g := ⟨fun a u => (Ser.isLocalHom_ser _).1 a (ly.1 _ u)⟩
  have sc (a) : An.scalars g a = algebraMap N.E.Λ M.Λ (MC.const W N.Λ a) := (OrdinaryZero.scalars_eq _ a).trans (IsScalarTower.algebraMap_apply (OO W) N.E.Λ M.Λ _)
  have cs : An.Consts g MC.Ints.e := ⟨MC.Ints.inj, MC.Fits.e_witt, fun v a => ⟨big.j v ⟨(a : PadicAlgCl p), OrdinaryZero.coe_ringOfIntegers_mem a⟩, big.e_j ..⟩, fun z b e => (sc b).trans (congrArg (algebraMap N.E.Λ M.Λ) (Subtype.ext
    ((H.const b).trans ((congrArg _ e).trans ((Z.z2 z).trans (IsScalarTower.algebraMap_apply _ ℂ_[p] C _)).symm))))⟩
  have rel := comp.pt.ker.trans (RingHom.ker_comp_of_injective g (IsFractionRing.injective _ M.Q)).le
  have kind (d) : An.IsKind 𝔬 d (Companions₂.zetaOfOperator 𝔬 d) := by cases d; exacts [.std, .dual]
  have le {T} (l : (ζ.X ⊔ S).DeepLE T) : (Companions₂.zetaOfOperator 𝔬 ζ.dual).X ⊔ S ≤ T := by rw [show ∀ d, (Companions₂.zetaOfOperator 𝔬 d).X = 𝔬.X by rintro (_ | _) <;> rfl, ← H.X_eq]; exact l.le
  have chr (i s) : An.chars (X.𝔱.fr _ S) g σ.v ζ.dual i s = M.y (σ.chr i.rev s) := (OrdinaryZero.chars_eq σ _ (le_sup_left.trans rel) i s).trans (congrArg M.y (OrdinaryZero.data_δ ..))
  obtain ⟨word, -, hon⟩ := comp.on
  obtain ⟨θ₀, un, hθ, td⟩ := exists_tends dp (Purity₃.AdicMatrixCoefficients.steady X.𝔱 _ 0 dp .crit) g
    (by rw [← map_natCast (algebraMap M.Λ M.Q), M.unit, map_natCast]; exact NeZero.ne (p : N.Λ)) hon.has
  obtain ⟨Θ, sys⟩ := td.exists_sys (kind ζ.dual)
  have gw : g (uT _ _ _).w = M.y (uP _ D Empty _).w := congrArg (M.y ·.w) (Dat.map_hom (O := OO W) (RankInduction₂.Rep.dat_mem fun a => Pl.uP_mem' (O := OO W) (D := D) (J := Empty) (.inl a)))
  obtain ⟨a, ω, φ, reg, cont, hω, main⟩ := An.critical_tw C dp X.𝔱 cs H.j rel (m := m) (by rw [gw]; exact M.flat) hon hθ (kind _) sys (place_mem σ)
    ((OrdinaryZero.inP_eq_dual σ).trans H.dual).symm
  obtain ⟨s, d, hd⟩ : ∃ (s : ℕ) (d : M.Λ), d * a * θ₀ 1 = (p ^ s : ℕ) := by
    obtain ⟨k, h⟩ := dv _ (M.regular.1 (reg.mul (M.regular.2 (M.unit.1 un))))
    obtain ⟨l, d, h⟩ := M.dvd_pow (b := p ^ k) (h.trans (by rw [map_pow, map_natCast]))
    exact ⟨k * l, d, by rw [Nat.cast_pow, pow_mul, h, mul_rotate]⟩
  have eq {T} (l) := meas_order (T := T) M sys hθ (le l) hd
  have ex := exists_chr σ M.y (sol.trans M.ker) (le_sup_right.trans rel)
  obtain ⟨η', e', unr⟩ := (ex i).2 ((algebraMap N.E.Λ M.Λ).comp M.e.toRingHom)
  have tw (s) : η' (σ.𝒯.π s) * M.y (σ.chr i s) = algebraMap N.E.Λ M.Λ (x.pt (σ.chr i s)) := (e' s).2.trans (congrArg (algebraMap N.E.Λ M.Λ) (M.e_y _))
  have η_eq : ∀ g, M.out (η' g) = η g ∧ M.e.toRingHom (η' g) = 1 := σ.𝒯.onto.forall.2 fun s =>
    ⟨((e' s).1.map M.out).mul_right_cancel (by rw [← map_mul, tw, M.out_y, hη, AlgHom.commutes]; rfl),
      ((e' s).1.map M.e.toRingHom).mul_eq_right.1 (by rw [← RingHom.map_mul, (e' s).2]; exact M.e.commutes _)⟩
  have w0 : M.e.toRingHom (g (uT _ _ _).w) = 0 := by rw [gw]; exact M.e_w
  have eω : M.e.toRingHom ω = Z.ω.val := by
    obtain ⟨w, hw⟩ := L.Blk.recip_surjective (primeUnit₂ : σ.v.Kˣ)
    have := map_dvd M.e.toRingHom (hω w (congrArg Units.val hw))
    rw [w0, zero_dvd_iff, RingHom.map_sub, sub_eq_zero, map_prod] at this
    refine this.trans (.trans (Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_) (det_eq_prod_character_artin σ flag (by rw [pt]; exact Z.ρ_eq) Z.ω_eq).symm)
    rw [chr, ← (ex _).1, hw]; exact M.e_y _
  refine ⟨{
    Λ := M.Λ, z2 := fun _ => rfl, out := M.out, e := M.e.toRingHom, loc := M.loc, s, Θ := fun T => (d * a) • Θ T, η', η_eq, φ, cont, ω := ω * η' (σ.𝒯.S.π primeUnit₂) ^ D.N
    nil := fun a => M.nil _ ((map_sub M.e _ _).trans (sub_eq_zero.2 (M.e.commutes _).symm))
    eq := fun T l => ⟨fun h => (eq l).1.trans (congrArg _ (eθ T l h)), (eq l).2 _ (eZ T l)⟩
    ext := fun T l 𝒯 π pr at_ hpr y _ hy => ?_ }⟩
  have hp (z) : η'.comp pr.toMonoidHom (𝒯.S.π z) = η' (σ.𝒯.S.π z) := congrArg η' (DFunLike.congr_fun hpr z)
  have one (g) : M.e.toRingHom (η'.comp pr.toMonoidHom g) = 1 := (η_eq _).2
  obtain ⟨F, con, zero, red⟩ := main T (le l) 𝒯 π at_ y
    (fun a => by rw [sc, hy]; exact (congrArg (algebraMap C _) (H.const a)).trans (IsScalarTower.algebraMap_apply ..).symm) (η'.comp pr.toMonoidHom)
    ⟨small_of _ one, fun g m => by obtain ⟨z, h, rfl⟩ := 𝒯.alone.onto g m; rw [hp, unr z h]⟩ primeUnit₂ rfl
  rw [hp] at con red
  obtain ⟨F', con, zero', red'⟩ := cont_scale M.e.toRingHom a _ one d hb ((eq l).2 _ (eZ T l)) con
  refine ⟨F', by rw [H.t]; exact con, fun fst χ h => zero' χ (zero (OrdinaryZero.inP_eq_dual σ).symm i.rev (fun z => hi (Fin.rev_eq_iff.1 z)) χ
    (fun s => algebraMap N.E.Λ M.Λ (x.pt (σ.chr i s))) (fun w => by rw [hp, σ.𝒯.π_recip, chr, Fin.rev_rev, tw]) ?_), fun y' r h => ?_⟩
  · rw [← H.t]
    refine collides σ c fst hb hb' (fun s => ?_) h
    rw [hy, pt]; exact congrArg (fun P => algebraMap C y.A (P.δ u (OrdinaryZero.arg σ s) i).1) (LocalAtP.NearRatio.map_comp_toK P.a)
  · have := red' (ω' := Z.ω) y' r h (red N.Λ M.e.toRingHom (fun _ => M.e.commutes _) w0 y' r h)
      (by rw [Units.val_mul, Units.val_pow_eq_pow_val, RingHom.map_mul, RingHom.map_pow, (η_eq _).2, one_pow, mul_one, eω])
    rw [twistedWeights_zero, H.t]; exact this

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.CompressionModel
