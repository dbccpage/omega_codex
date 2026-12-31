import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.VanishingOrderDefs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.GaloisWeilCharacters
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.OrdinaryRatio
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Local
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.TangentVectors
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.OrdinaryZero
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open ArtinSoluble.L (HasDeg)
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O R : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {n : ℕ} {B : Bases O A} {𝔜 : Chain O A} [CommRing R]

section
variable (σ : Site k u) (s : σ.v.K.fixingSubgroup)
def arg : Dec u.1.1 := σ.e (if k.dual then s⁻¹ else s)
variable (k) in
def sgn (h : ℤ) : ℤ := if k.dual then -h else h

theorem inP_eq_dual : An.inP σ.v = k.dual := by
  obtain ⟨γ, e, -⟩ := σ.conj
  rw [← σ.side, Gal.up, An.inP, decide_eq_decide, ← e, ← inv_inv γ.1, ← D.B.place_mul, D.place_mem_P, D.place_mem_P]
  exact (mul_mem_cancel_right (inv_mem (D.K.le γ.2))).symm

theorem ε_arg (h) : D.K.ε (arg σ s).1 ^ sgn k h = MC.fixingCyclotomicCharacter s ^ h := by
  obtain ⟨γ, -, e⟩ := σ.conj
  have q s : D.K.ε (σ.e s).1 = MC.fixingCyclotomicCharacter s := by rw [e, D.K.ε.map_mul, D.K.ε.map_mul, D.K.ε.map_inv, mul_inv_cancel_comm]; exact D.B.eps_dec
  rw [arg, q, sgn]; split_ifs <;> simp

theorem arg_mem (h : HasDeg s.1 0) : (arg σ s).1.1 ∈ u.1.1.place.I := by
  obtain ⟨γ, pl, e⟩ := σ.conj
  have : (σ.e s).1.1 ∈ u.1.1.place.I := by
    rw [← pl, e]
    change γ.1 * D.B.dec σ.v.emb s * γ.1⁻¹ ∈ _
    simpa [Place.mem_I_smul, mul_assoc] using (D.B.dec_mem_I (g := σ.v.emb)).2 h
  rw [arg]; split_ifs
  exacts [by rw [map_inv σ.e]; exact u.1.1.place.I.inv_mem this, this]

variable [Algebra O R] {z : PlainUniversalRingEmpty O D n →ₐ[O] R} {𝔠 : Cond D.K}

theorem data_δ (v g i) : plainDataHom O D n ((uT O D.K n).δ v g i) = (uP O D Empty n).δ v g i := by
  have : (uT O D.K n).map (plainDataHom O D n) = (uP O D Empty n).dat := Dat.map_hom (Rep.dat_mem fun a => Pl.uP_mem' (O := O) (D := D) (J := Empty) (n := n) (.inl a))
  exact congrArg (·.δ v g i) this

theorem eqns {U : Type} [CommRing U] [Algebra O U] (z : U →ₐ[O] R) (P : RankInduction₂.Loc D.K n U) (l : 𝔠.ideal O P ≤ RingHom.ker z) (v : WildPrime D.K) (g) :
    (P.c v g).y.map z ∈ tri n R (up v.1) ∧ (∀ i, z ((P.c v g).y i i) = z (P.δ v g i)) ∧
      ∀ (i : Fin (n + 1)) h, 𝔠.wt v i = some h → g.1.1 ∈ v.1.place.I → z (P.δ v g i) = epow O g.1 h :=
  ⟨fun i k o => l (Ideal.subset_span (Cond.Eqn.tri v g i k o)), fun i => (RingHom.sub_mem_ker_iff z).1 (l (Ideal.subset_span (Cond.Eqn.chr v g i))),
    fun i h e m => ((RingHom.sub_mem_ker_iff z).1 (l (Ideal.subset_span (Cond.Eqn.wt v g i h e m)))).trans (z.commutes _)⟩
theorem le_conditionSolutionIdeal {H} : 𝔠.ideal O (uP O D Empty n).toLoc ≤ conditionSolutionIdeal O (0 : Exp Empty n) H 𝔠 S := le_sup_right

theorem det_rep [IsCNL R] [IsLocalHom z] (l : conditionSolutionIdeal O 0 D.K.G 𝔠 S ≤ RingHom.ker z) :
    (k.rep ((uP O D Empty n).map z).mat (D.B.loc D.K.K σ.v.emb s)).det = ∏ i, z ((uP O D Empty n).δ u (arg σ s) i) := by
  have pl := (Std.plainSolutionIdeal_le ⟨⟨(·.elim), (·.elim), (·.elim)⟩, .inl rfl⟩ z).1 (le_sup_left.trans l)
  set P := (uP O D Empty n).map z
  have mul x y : (toMat P.t (P.mul 0 x y)).det = (toMat P.t x).det * (toMat P.t y).det := by rw [Pl.mul, dmul_zero_exp_eq_omul, toMat_orderMul, Matrix.det_mul]
  have mat g : P.mat g = toMat P.t (P.r g) := by rw [Sol.mat, pl.x]
  have hom g h : (P.mat (g * h)).det = (P.mat g).det * (P.mat h).det := by rw [mat, mat, mat, ← mul, Subgroup.coe_mul, pl.mul _ g.2 _ h.2, LocalAtP.star, if_pos (D.K.le g.2)]
  have un : IsUnit (toMat P.t (P.j u).y).det := by
    have : (P.j u).y.map (residue R) = 1 := by
      rw [← RingHom.mapMatrix_apply, ← map_one (residue R).mapMatrix, ← sub_eq_zero, ← map_sub]
      exact Matrix.ext fun i k => (residue_eq_zero_iff _).2 (Pl.uP_mem z (.inl (.j u (.y i k))))
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det, RingHom.mapMatrix_apply, map_toMat, this]; simp
  have c (g : Dec u.1.1) : (P.mat g).det = ∏ i, z ((uP O D Empty n).δ u g i) := un.mul_right_cancel <| by
    rw [mat, ← mul, pl.frame, mul, mul_comm, FlaggedLoci.det_tri P.t (y := (P.c u g).y) (u := up u.1.1) (eqns z _ (le_conditionSolutionIdeal.trans l) u g).1]
    exact congrArg (· * _) (Finset.prod_congr rfl fun i _ => (eqns z _ (le_conditionSolutionIdeal.trans l) u g).2.1 i)
  obtain ⟨γ, -, e⟩ := σ.conj
  rw [← c, arg, e, hom, mul_comm, ← hom, inv_mul_cancel_left, Kind.rep]
  split_ifs <;> simp
end

section
variable {j : ℤ}
theorem h_def (i) : D.h i = D.κ * (D.b - i.1 : ℤ) := rfl
theorem N_def : D.N = 2 * D.b + 1 := rfl
theorem twistedWeights_eq_ite (i : Fin (2 * D.b + 2 * D.b + 1 + 1)) : twistedWeights₂ D _ j i = if i.1 ≤ 2 * D.b then D.κ * (D.b - i.1 : ℤ) + |j| else D.κ * (3 * D.b + 1 - i.1 : ℤ) := by
  simp only [twistedWeights₂, h_def, Fin.val_ofNat, N_def]
  by_cases l : i.1 ≤ 2 * D.b
  · rw [if_pos l, if_pos (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [if_neg l, if_neg (by omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), add_zero]; congr 1; omega

theorem abs_eq_sgn (hj : 2 * D.h 0 + 2 ≤ sgn k j) : |j| = sgn k j := by
  have : 0 ≤ D.h 0 := by simp [h_def]; positivity
  rw [← abs_of_nonneg (a := sgn k j) (by omega), sgn]; split_ifs <;> simp

theorem twistedWeights_add_two_le (hj : 2 * D.h 0 + 2 ≤ sgn k j) (a b : Fin (2 * D.b + 2 * D.b + 1 + 1)) (l : a < b) : twistedWeights₂ D _ j b + 2 ≤ twistedWeights₂ D _ j a := by
  have hj : 2 * (D.κ * D.b : ℤ) + 2 ≤ |j| := by simpa [abs_eq_sgn hj, h_def] using hj
  have two : (2 : ℤ) ≤ D.κ := mod_cast D.two_le_κ
  have lt : (a.1 : ℤ) + 1 ≤ b.1 := by omega
  rw [twistedWeights_eq_ite, twistedWeights_eq_ite]; split_ifs with x y y
  · nlinarith only [two, lt]
  · omega
  · nlinarith only [two, lt, hj]
  · nlinarith only [two, lt]

theorem comps_c (v g i k) : comps O D n (((uQ O D Empty n).c v g).y i k) = ((uP O D Empty n).c v g).y i k := by
  have a := congrArg (fun P => (P.c v g).y i k) (Lo.map_plainLocalToUniversal (O := O) (D := D) (n := n))
  have b := Pl.map_hom (O := O) (P := { uP O D Empty n with t := 0 }) fun a => by
    have := Pl.uP_mem' (O := O) (D := D) (J := Empty) (n := n) a
    rcases a with ((_ | _ | _) | _ | _ | _) | _
    exacts [this, zero_mem _, this, this, this, this, this]
  exact (congrArg (Pl.hom O { uP O D Empty n with t := 0 }) a).trans (congrArg (fun P => (P.c v g).y i k) b)

theorem sub_c {c m} (h : c + m ≤ n) (v g i k) : subSolutionHom O D n c m (((uP O D Empty m).c v g).y i k) = ((uP O D Empty n).c v g).y (sh c i) (sh c k) :=
  congrArg (fun P => (P.c v g).y i k) (NearRatio.map_subSolutionHom (O := O) (D := D) h)

theorem sh_val {c m} (h : c + m ≤ n) (i : Fin (m + 1)) : (sh c i : Fin (n + 1)).1 = c + i := Nat.mod_eq_of_lt (by omega)

variable (σ : Site k u) (P : Pt S N B) {g : Dec u.1.1} (m : g.1.1 ∈ u.1.1.place.I)
include σ m

theorem c_wt (i) : P.a (((uP O D Empty _).c u g).y i i) = epow O g.1 (sgn k (-D.h i)) := by
  have e := eqns P.z _ (le_conditionSolutionIdeal.trans P.flag) u g
  rw [AlgHom.comp_apply, sub_c (by omega), e.2.1]
  refine e.2.2 _ _ (FlaggedLoci.blk_wt.2 ?_) m
  rw [sh_val (by omega), σ.side, sgn, h_def]
  exact ⟨⟨u.2, by omega, by omega⟩, by split_ifs <;> simp⟩

theorem linked_wt {y : PlainUniversalRingEmpty O D (2 * D.b) →ₐ[O] N.Λ} {z'} (cp : y.comp (comps O D _) = P.a.comp (comps O D _)) (hj : 2 * D.h 0 + 2 ≤ sgn k j)
    (L : Linked (E := N.E) 𝔜 S u j y (P.z.comp (toK O D Empty _)) z') {𝔠} (l : conditionSolutionIdeal O 0 D.K.G 𝔠 S ≤ RingHom.ker z') (i) :
    z' ((uP O D Empty _).δ u g (.rev i)) = epow O g.1 (sgn k (twistedWeights₂ D _ j i)) := by
  have le : D.N + 2 * D.b ≤ 2 * D.b + 2 * D.b + 1 := by rw [N_def]; omega
  rw [← (eqns z' _ (le_conditionSolutionIdeal.trans l) u g).2.1, twistedWeights_eq_ite]; split_ifs with h
  · obtain ⟨a, ha⟩ : ∃ a : Fin (2 * D.b + 1), (a.1 : ℤ) = 2 * D.b - i.1 := ⟨⟨2 * D.b - i, by omega⟩, by simp only; omega⟩
    rw [show i.rev = sh D.N a from Fin.ext (by rw [sh_val le, Fin.val_rev, N_def]; omega)]
    have e := DFunLike.congr_fun cp (((uQ O D Empty _).c u g).y a a)
    rw [AlgHom.comp_apply, AlgHom.comp_apply P.a, comps_c, c_wt σ P m] at e
    refine (congrFun₂ (L.twist.2.2.2 u g) a a).trans ((congrArg (_ * ·) e).trans ?_)
    rw [if_pos rfl, abs_eq_sgn hj, show sgn k (D.κ * (D.b - i.1 : ℤ) + sgn k j) = j + sgn k (-D.h a) by simp only [sgn, h_def, ha]; split_ifs <;> ring]
    simp only [epow, zpow_add, Units.val_mul, RingHom.map_mul]
  obtain ⟨a, ha⟩ : ∃ a : Fin (2 * D.b + 1), (a.1 : ℤ) = 4 * D.b + 1 - i.1 := ⟨⟨4 * D.b + 1 - i, by omega⟩, by simp only; omega⟩
  rw [show i.rev = sh 0 a from Fin.ext (by rw [sh_val (by omega), Fin.val_rev]; omega), ← sub_c (by omega), ← AlgHom.comp_apply, L.first, AlgHom.comp_assoc, NearRatio.toK_comp_subSolutionHom (by omega)]
  refine ((congrArg (fun P => (P.c u g).y a a) (NearRatio.map_comp_toK P.a)).trans (c_wt σ P m a)).trans ?_
  congr 2; rw [h_def, ha]; ring

omit m in
theorem linked_chr {y z'} (L : Linked (E := N.E) 𝔜 S u j y (P.z.comp (toK O D Empty _)) z') (a : Fin (2 * D.b + 1)) :
    ∃ i, twistedWeights₂ D _ j i = -D.h a ∧ ∀ s, z' ((uP O D Empty _).δ u (arg σ s) (.rev i)) = P.a (σ.chr a s) := by
  have le : 0 + 2 * D.b ≤ 2 * D.b + 2 * D.b + 1 := by omega
  refine ⟨(sh 0 a).rev, ?_, fun s => ?_⟩
  · rw [twistedWeights_eq_ite, Fin.val_rev, sh_val le, if_neg (by omega), h_def, ← mul_neg]; congr 1; have := N_def (D := D); omega
  have e : subSolutionHom O D _ 0 _ (σ.chr a s) = (uP O D Empty _).δ u (arg σ s) (sh 0 a) := congrArg (·.δ u (arg σ s) a) (NearRatio.map_subSolutionHom (O := O) (D := D) le)
  rw [Fin.rev_rev, ← e, ← AlgHom.comp_apply, L.first, AlgHom.comp_assoc, NearRatio.toK_comp_subSolutionHom le]
  exact congrArg (·.δ u (arg σ s) a) (NearRatio.map_comp_toK P.a)
end

open Pat (OO)
variable {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {k : Kind (OO W) D} (σ : Site k u) (𝔣 : Frame W n S)

theorem chars_eq {g : 𝕋 (OO W) D.K n →+* R} (l : rel₀ _ n S ≤ RingHom.ker g) (i s) : An.chars 𝔣 g σ.v k.dual i s = g ((uT (OO W) D.K n).δ u (arg σ s) i.rev) := by
  obtain ⟨γ, pl, e⟩ := σ.conj
  have q s : S.loc u.1.1.place (σ.e s).1.1 = S.loc (D.B.place σ.v.emb) (D.B.dec σ.v.emb s) := by rw [e, ← pl]; exact S.loc_smul γ.2 ..
  rw [← (RingHom.sub_mem_ker_iff g).1 (l (𝔣.δ u (arg σ s) i.rev)), An.chars, if_pos (inP_eq_dual σ), arg, q, cond_eq_if]

variable [Algebra (OO W) R] (g : 𝕋 (OO W) D.K n →ₐ[OO W] R)

theorem scalars_eq (a) : An.scalars g.toRingHom a = MC.const W R a := g.commutes _

theorem hasWts (l : rel₀ _ n S ≤ RingHom.ker g) {h : Fin (n + 1) → ℤ} (gap : ∀ a b, a < b → h b + 2 ≤ h a)
    (e : ∀ (x : Dec u.1.1) i, x.1.1 ∈ u.1.1.place.I → g ((uT (OO W) D.K n).δ u x (.rev i)) = epow (OO W) x.1 (sgn k (h i))) : An.HasCrystallineWeights 𝔣 g.toRingHom σ.v k.dual h where
  anti a b l := by have := gap a b l; omega
  gap a b := by
    rcases lt_trichotomy a b with l | rfl | l
    exacts [by have := gap _ _ l; omega, by omega, by have := gap _ _ l; omega]
  eq i s z := by
    refine ((chars_eq σ 𝔣 (g := g.toRingHom) l i s).trans (e _ i (arg_mem σ s z))).trans ?_
    rw [scalars_eq, epow, ε_arg, ← padicIntHom_unique ((MC.const W (OO W)).comp (algebraMap ℤ_[p] W))]; rfl

variable [Algebra (L.Op.Witt p) W] [MC.Ints p W] [MC.Fits p W] [Companions₂.Big D W]

theorem coe_ringOfIntegers_mem {K : L.PField p} (a : An.NormalClosureIntegers K) : ((a : PadicAlgCl p) : ℂ_[p]) ∈ ArtinSoluble.C.Rec.CompletedUnramifiedIntegers p K := by
  have m (τ : K →ₐ[ℚ_[p]] PadicAlgCl p) x : τ x ∈ (ArtinSoluble.C.Rec.CompletedUnramifiedField p K).comap (algebraMap _ ℂ_[p]) :=
    Subring.le_topologicalClosure _ (Subring.subset_closure (.inl ⟨(IsScalarTower.toAlgHom _ _ _).comp τ, x, rfl⟩))
  let B : Subalgebra ℚ_[p] (PadicAlgCl p) := ⟨((ArtinSoluble.C.Rec.CompletedUnramifiedField p K).comap (algebraMap _ ℂ_[p])).toSubsemiring, fun c => m K.val (algebraMap _ _ c)⟩
  have := Algebra.IsAlgebraic.of_injective B.val Subtype.val_injective
  have l : IntermediateField.normalClosure ℚ_[p] K (PadicAlgCl p) ≤ Algebra.IsAlgebraic.toIntermediateField B := iSup_le fun τ _ ⟨x, e⟩ => e ▸ m τ x
  exact ⟨l a.2.1, a.2.2⟩

theorem consts [Algebra (L.Loc.Z2 p) R] (z2 : ∀ z : L.Loc.Z2 p, algebraMap _ R z = MC.const W R (algebraMap (L.Op.Witt p) W (algebraMap _ _ z))) : An.Consts g.toRingHom MC.Ints.e where
  inj := MC.Ints.inj
  witt := MC.Fits.e_witt
  ok v a := ⟨Companions₂.Big.j v ⟨(a : PadicAlgCl p), coe_ringOfIntegers_mem a⟩, Companions₂.Big.e_j ..⟩
  z2 z b e := by rw [scalars_eq, z2]; exact congrArg _ (MC.Ints.inj (e.trans (MC.Fits.e_witt (O := W) (algebraMap _ (L.Op.Witt p) z)).symm))

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.OrdinaryZero
