import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomialHartogs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.OperatorKind
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.MeasureDivisibility.DivisibilityDescent
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.MeasureDivisibility.GenericLift
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.MeasureDivisibility.KuriharaGammaRatio
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lift
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaRules
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Dual
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Thin
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
namespace ArtinAllFields.EF.Rat
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
open MC (measureRingMap Xi)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔨 : MC.GlobalChoices₂ D.B}

namespace Mn
variable {O C R Λ : Type} [CommRing O] [IsScal p O] [CommRing C] [CommRing R] [CommRing Λ]

theorem val_alg [IsDomain R] {k : Type} [Field k] {d : Λ →+* C} {g : C →+* k} {s : C →+* R} {Y} (ker : RingHom.ker g = Y) (le : Y ≤ RingHom.ker s) {J : Ideal Λ}
    (hJ : ∀ x, x ∈ J ↔ d x ∈ Y) {t v θ a b} (un : ∀ φ : _ →+* k, φ.comp (gen J) = g.comp d → v = φ t) (reg : ∃ a c, s c ≠ 0 ∧ g c * v = g a ∧ s c * θ = s a)
    (h : ∀ a' b', gen J b' * t = gen J a' → a * d b' - d a' * b ∈ Y) : s a = s b * θ := by
  subst ker
  obtain rfl : J = RingHom.ker (g.comp d) := Ideal.ext hJ
  have := RingHom.ker_isPrime (g.comp d)
  obtain ⟨φ, e⟩ : ∃ φ : _ →+* k, ∀ x, φ (gen (RingHom.ker (g.comp d)) x) = g (d x) :=
    ⟨IsFractionRing.lift (g.comp d).kerLift_injective, fun _ => IsFractionRing.lift_algebraMap ..⟩
  obtain ⟨⟨x, y, ne⟩, q⟩ := IsLocalization.surj (nonZeroDivisors (Λ ⧸ RingHom.ker (g.comp d))) t
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  replace ne : g (d y) ≠ 0 := fun z => nonZeroDivisors.ne_zero ne (Ideal.Quotient.eq_zero_iff_mem.2 z)
  replace q : gen _ y * t = gen _ x := (mul_comm ..).trans q
  obtain ⟨a', c, nc, e₁, e₂⟩ := reg
  have h₁ := h _ _ q
  have h₂ := congrArg φ q
  have h₃ := @le (c * a - b * a')
  simp only [RingHom.mem_ker, map_mul, map_sub, e, ← un φ (RingHom.ext e)] at h₁ h₂ h₃
  replace h₃ := h₃ (mul_left_cancel₀ ne (by linear_combination g c * h₁ - g c * g b * h₂ + g (d y) * g b * e₁))
  exact mul_left_cancel₀ nc (by linear_combination h₃ - s b * e₂)

theorem val_eq [IsDomain R] {𝔣 : RankInduction₂.Frame W n S} {𝔫 Y θ T a c} {s : 𝒰 (OO W) D.K n →+* R} (line : 𝔣.IsLine 𝔫 (RankInduction₂.hecke Y))
    (v : MC.IsVal 𝔣 𝔫 (RankInduction₂.data (OO W) D.K n).toRingHom Y s θ) (cen : MC.Central 𝔫 T) (h : 𝔣.ThU Y T a c) : s a = s c * θ T := by
  obtain ⟨le, k, _, g, val, ker, has, reg⟩ := v
  exact val_alg (d := (RankInduction₂.data (OO W) D.K n).toRingHom) (J := RankInduction₂.hecke Y) ker le (fun _ => .rfl)
    (fun φ e => congrFun (line.unique φ (val := val) (by rwa [e])) T) (reg T cen) h

variable [IsCNL C] [IsCNL R] [IsCNL Λ]

theorem exists_rep [Algebra O R] {s : 𝒰 O D.K n →ₐ[O] R} {P : PlainUniversalRingEmpty O D n →ₐ[O] R} (l : JetLifting.IsLift S s (P.comp (toK O D Empty n))) (le : S ≤ T) (ne : (MC.tames T).Nonempty)
    (k : Kind O D) : ∃ ρ, MC.Small T ρ ∧ RepAt k P ρ ∧ ρ = cond k.dual (MC.dualRep (MC.asHom ((uS O D.K n).map s).mat)) (MC.asHom ((uS O D.K n).map s).mat) := by
  have := l.loc
  have h := (sols_le_ker s).1 ((sols_anti le).trans (le_sup_left.trans l.le))
  have e : ((uP O D Empty n).map P).mat = ((uS O D.K n).map s).mat := by
    have := NearRatio.map_comp_toK P
    rw [← l.eq, JetLifting.map_comp, JetLifting.map_plainToLadder] at this
    exact congrArg (·.mat) this.symm
  have m (g i j) : ((((uS O D.K n).map s).x g).y - 1) i j ∈ maximalIdeal R := fun u =>
    RankInduction₂.Rep.universalSolution_coord_mem_maximalIdeal (O := O) (.x g (.y i j)) (IsUnit.of_map s _ (by simpa [Sol.co, ElementCoordinate.val, Matrix.one_apply, apply_ite s] using u))
  simp only [RepAt, e, Kind.rep]
  generalize (uS O D.K n).map s = Q at h m
  let ρ : MatRep D.K.G (Fin (n + 1)) R := ⟨⟨Q.mat, by simp [Sol.mat, h.rep.one]⟩, fun _ _ => by simp [Sol.mat, h.rep.mul, ← toMat_orderMul]⟩
  have sm : MC.Small T ρ := by
    have e (g i j) : (ρ g - 1) i j = wt Q.t i j * ((Q.x g).y - 1) i j := by
      conv_lhs => rw [← toMat_one Q.t]
      exact (mul_sub ..).symm
    refine ⟨⟨JetLifting.p_mem s, fun i j => ?_, fun g m => by simp [ρ, Sol.mat, h.unr g m]⟩, fun g i j => e g i j ▸ Ideal.mul_mem_left _ _ (m g i j), ne⟩
    simp only [fun g => eq_add_of_sub_eq (e g i j)]
    exact ((h.rep.cont (.y i j)).const_smul (wt Q.t i j)).add (.const ((1 : Mat n R) i j))
  rw [show MC.asHom Q.mat = ρ from MC.asHom_eq ρ]
  cases k.dual
  · exact ⟨ρ, sm, fun _ => rfl, rfl⟩
  refine ⟨MC.dualRep ρ, ⟨⟨sm.1.1, fun i j => (sm.1.2 j i).comp continuous_inv, fun g m => ?_⟩, fun g i j => ?_, ne⟩, fun _ => rfl, rfl⟩
  · simpa [MC.dualRep, sm.1.3 g m] using (ρ.map_mul g g⁻¹).symm
  · rw [← Matrix.transpose_one]; exact sm.one g⁻¹ j i

section
variable [Algebra O C] [Algebra O R] [Algebra O Λ] [PComplete p C] [PComplete p R] [PComplete p Λ] {k : Kind O D} {ρ : MatRep D.K.G (Fin (n + 1)) C}

theorem xi_map (h : MC.Small T ρ) (f : C →ₐ[O] R) [IsLocalHom f.toRingHom] :
    Associated (measureRingMap f.toRingHom (Xi D.B k.t ((algebraMap O C).comp k.j) ρ T)) (Xi D.B k.t ((algebraMap O R).comp k.j) (ρ.map f.toRingHom) T) := by
  obtain ⟨b, hb, H⟩ := MC.Xi_map D.B k.t ((algebraMap O C).comp k.j) h le_rfl f.toRingHom
  obtain ⟨u, hu, e⟩ := H T le_rfl
  rw [e, ← f.comp_algebraMap]
  exact associated_unit_mul_left _ _ ((hu.map _).mul (hb.map _))

theorem descend [IsDomain Λ] (h : MC.Small T ρ) {f : C →ₐ[O] R} [lf : IsLocalHom f] (fin : f.Finite) (inj : Function.Injective f) (σ : C →ₐ[O] Λ) [lσ : IsLocalHom σ] {θ Θ a}
    (ne : σ a ≠ 0) (as : Associated Θ (Xi D.B k.t ((algebraMap O R).comp k.j) (ρ.map f.toRingHom) T)) (e : ∀ c, f (meas θ c) = f a * meas Θ c) :
    ∃ θ', (∀ c, σ (meas θ c) = meas θ' c) ∧ (∃ c ≠ 0, Xi D.B k.t ((algebraMap O Λ).comp k.j) (ρ.map σ.toRingHom) T ∣ algebraMap Λ _ c * θ') ∧
      ∃ c ≠ 0, θ' ∣ algebraMap Λ _ c * Xi D.B k.t ((algebraMap O Λ).comp k.j) (ρ.map σ.toRingHom) T := by
  have : IsLocalHom f.toRingHom := ⟨lf.1⟩
  have : IsLocalHom σ.toRingHom := ⟨lσ.1⟩
  exact ⟨measureRingMap σ.toRingHom θ, fun c => (MC.BoundaryRing₂.cf_amap_eq_map_cf σ.toRingHom ..).symm,
    assoc_descend fin inj σ.toRingHom ne (as.trans (xi_map h f).symm) (xi_map h σ) fun U g k => e (U, g, k)⟩
end

variable [Algebra (ArtinSoluble.L.Op.Witt p) W] (X : Ctx W A)

theorem letter_eq (c : OpenSubgroup T.LevelClassGroup × T.LevelClassGroup × ℤ) : ∃ c', MC.ThetaCoefficientIndex.Terms ⟨T, c.1, c.2.1, c.2.2⟩ c' ∧ ∀ 𝔷, X.letter n S 𝔷 T c = 𝔷.seq _ c' := by
  have h := Classical.epsilon_spec (MC.ThetaCoefficientIndex.exists_terms D.fixed_K ⟨T, c.1, c.2.1, 0⟩)
  refine ⟨_, ?_, fun _ => by rw [Ctx.letter]⟩
  exact ⟨h.stages, fun _ => rfl, h.mem⟩

theorem central (𝔬 : MC.FieldChoices 𝔨 X.𝔱.𝔫) (d) (le : 𝔬.X ⊔ S ≤ T) (c) : MC.Central X.𝔱.𝔫 (X.letter n S (cond d 𝔬.patchedTheta.dual 𝔬.patchedTheta) T c) := by
  obtain ⟨c', t, e⟩ := letter_eq (n := n) (S := S) X c
  rw [e]; cases d
  exacts [𝔬.central (𝔬.isSeq le t), 𝔬.central_dual (𝔬.isSeq le t)]

theorem meas_eq {𝔷 : MC.OperatorMeasure X.𝔱.𝔫} {θ : _ → R} {Θ} (h : 𝔷.IsSys (X.𝔱.fr n S) θ Θ) (le : 𝔷.X ⊔ S ≤ T) (c) : meas (Θ T) c = θ (X.letter n S 𝔷 T c) := by
  obtain ⟨c', t, e⟩ := letter_eq (n := n) (S := S) X c
  rw [e]; exact h ⟨T, c.1, c.2.1, c.2.2⟩ _ le t

open scoped JetLifting in
theorem both [MC.Ints p W] [MC.Fits p W] (inp : MC.Inputs) (hn : 0 < n) (un : X.B.Under X.𝔜) (wit : MC.HasWitness (X.B.pt 0 n) ∧ MC.HasSum A (X.B.pt 0 n))
    (𝔬 : MC.FieldChoices 𝔨 X.𝔱.𝔫) (d) : ∀ᶠ S in high A, MC.Simple (X.𝔱.fr n S) X.𝔱.𝔫 (RankInduction₂.hecke (sheet X.𝔜 S n)) →
    ∀ (R : Type) [CommRing R] [IsCNL R] [IsDomain R] [PComplete p R] [Algebra (OO W) R] s (P : PlainUniversalRingEmpty (OO W) D n →ₐ[OO W] R) θ ρ, IsLocalHom P → JetLifting.IsLift S s (P.comp (toK _ D Empty n)) →
    parallelLocus 0 (X.B.pt 0 n) {} S ≤ RingHom.ker P → MC.IsVal (X.𝔱.fr n S) X.𝔱.𝔫 (RankInduction₂.data (OO W) D.K n).toRingHom (sheet X.𝔜 S n) s.toRingHom θ → RepAt (𝔬.kind W d) P ρ →
    ∀ T ≥ 𝔬.X ⊔ S, (MC.tames T).Nonempty → ∃ Θ, Associated Θ (Xi D.B (𝔬.kind W d).t ((algebraMap _ R).comp (𝔬.kind W d).j) ρ T) ∧
      ∀ c, meas Θ c = θ (X.letter n S (cond d 𝔬.patchedTheta.dual 𝔬.patchedTheta) T c) := by
  filter_upwards [𝔬.main inp hn (X.𝔜.base 0 n) (X.B.isBase 0 n) (fun _ => .inl) (un 0 n) wit.1 wit.2,
    𝔬.main_dual inp hn (X.𝔜.base 0 n) (X.B.isBase 0 n) (fun _ => .inl) (un 0 n) wit.1 wit.2, high_le far_isLevel]
    with S M M' lev si R _ _ _ _ _ s P θ ρ lP l ge v rep T le ne
  have ls := l.loc
  have ch := v.isOpChar si ⟨(NearRatio.loc_comp ls (RankInduction₂.data _ _ _)).1⟩
  obtain ⟨ρ', -, rep', e⟩ := exists_rep l (le_sup_right.trans le) ne (𝔬.kind W d)
  rw [show ρ = ρ' from MonoidHom.ext fun g => (rep g).trans (rep' g).symm, e, show (algebraMap _ R).comp (𝔬.kind W d).j = (MC.const W R).comp MC.Ints.unr from rfl]
  have as {N} {a b : MC.𝔸 R T.LevelClassGroup} (h : MC.Sim N a b) : Associated a b := by
    obtain ⟨u, c, hu, hc, -, rfl⟩ := h
    exact associated_unit_mul_left _ _ ((hu.map _).mul hc)
  cases d
  · obtain ⟨Θ, h⟩ := 𝔬.exists_sys lev.2 ch
    exact ⟨Θ T, as (M R s P Θ ls lP ge l.eq ⟨_, θ, v, h⟩ T le), meas_eq X h le⟩
  · obtain ⟨Θ, h, -⟩ := 𝔬.exists_sys_dual lev.2 ch
    exact ⟨Θ T, as (M' R s P Θ ls lP ge l.eq ⟨_, θ, v, h⟩ T le), meas_eq X h le⟩

theorem high_generic {B : Bases O A} {𝔜} (un : B.Under 𝔜) (a n b) : ∀ᶠ S in high A, ∃ G : Generic S (B.P a n b S) (𝔜.pt a n),
    parallelLocus 0 (B.pt a n) {} S ≤ RingHom.ker (G.f.comp G.P) ∧ (Cond.locus {} (𝔜.pt a n) S).IsPrime ∧ ((RankInduction₂.blk D b).locus (𝔜.pt a n) S).IsPrime ∧
    Cond.locus {} (𝔜.pt a n) S ≤ (RankInduction₂.blk D b).locus (𝔜.pt a n) S ∧ (RankInduction₂.blk D b).locus (𝔜.pt a n) S ≤ RingHom.ker (G.f.comp G.s) ∧
    RegAt (Cond.locus {} (𝔜.pt a n) S) (RingHom.ker (G.f.comp G.s)) := by
  have y := 𝔜.base a n
  have h := B.isBase a n
  filter_upwards [high_le JetLifting.far_based, high_le y.eventually_isUnobstructed, high_le (Lo.eventually_far_un h), high_le (MC.parallelLocus_le h), (un a n).locus h y] with S ba U V pl li
  have c := (Lo.blk_core (b := b)).trans V.core
  have L := V.isLocus Lo.par_blk c
  obtain ⟨𝔮, N, l⟩ := li _ Lo.par_blk c
  have ge := (Ideal.comap_mono (f := plainToLadder O D n) N.ge).trans (Eq.le l)
  obtain ⟨G⟩ := exists_generic ba U y.prime.ne_top L.min.1.1 (le_sup_left.trans L.min.1.2) ((plain_good U).mono ge) ((Ideal.comap_mono L.le).trans (Eq.ge (un a n)))
  exact ⟨G, (pl _ Lo.par_blk c).trans G.ker_eq.ge, (U.nice (sheet_at U)).prime, (U.nice (blk_at U)).prime,
    regular U ba (P := G.f.comp G.P) (G.lift.map G.f) G.le (by rw [G.ker_eq]; exact ge) (by rw [G.ker_eq]; exact L.avoids)⟩
end Mn

open Mn in
theorem Ctx.Ok.main [Algebra (ArtinSoluble.L.Op.Witt p) W] [MC.Ints p W] [MC.Fits p W] {X : Ctx W A} (ok : X.Ok) (inp : MC.Inputs)
    (wit : ∀ n, MC.HasWitness (X.B.pt 0 n) ∧ MC.HasSum A (X.B.pt 0 n)) (𝔬 : MC.FieldChoices 𝔨 X.𝔱.𝔫) (d : Bool) (bd : X.Bounded (cond d 𝔬.patchedTheta.dual 𝔬.patchedTheta) (𝔬.kind W d)) :
    X.Main (cond d 𝔬.patchedTheta.dual 𝔬.patchedTheta) (𝔬.kind W d) := by
  intro n b seg
  filter_upwards [both X inp (by have := seg.le; have := D.two_le; omega) ok.under (wit n) 𝔬 d, high_generic ok.under 0 n b, bd seg, ok.form_comp seg, ok.line 0 n b,
    MC.simple_sheet inp (X.𝔜.base 0 n) (X.B.isBase 0 n) (fun _ => .inl) (ok.under 0 n) b] with S M ⟨G, pl, q, q', l₁, l₂, reg⟩ bd fc line ⟨icc, si⟩ 𝔭 _ ge _ _ a ⟨g, fm⟩
  refine ⟨toK _ D Empty n (a 1), fm.one, fun E z loc hz ne τ χ α prim sm fit x hx => ?_⟩
  have fm : X.FormAt b 1 _ a := ⟨g, fm.mono ge⟩
  have dp := τ.le.trans τ.le'
  obtain ⟨γ, th⟩ := fc 1 one_pos a fm
  obtain ⟨mem, bd⟩ := bd _ dp prim
  have eq (r) : G.s (plainToLadder _ D n r) = G.P (toK _ D Empty n r) := AlgHom.congr_fun G.lift.eq r
  obtain ⟨θ₀, e₀⟩ := bd 1 one_pos a G.C (G.s.comp (plainToLadder _ D n)).toRingHom fm ⟨(NearRatio.loc_comp G.lift.loc _).1⟩
    ((γ.ker.ge.trans ((Ideal.ker_le_comap _).trans γ.pt.le)).trans fun r m => (map_eq_zero_iff G.f G.inj).1 (l₂ m))
  have : PComplete p G.C := .of_mem _ (JetLifting.p_mem G.P)
  have := JetLifting.local_comp G.f G.P
  have : PComplete p G.R := .of_mem _ (JetLifting.p_mem (G.f.comp G.P))
  have s₀ := si (X.𝔱.fr n S) X.𝔱.𝔫 _ ⟨le_rfl, icc.1.trans icc.2⟩ (q.comap _)
  obtain ⟨θ, v⟩ := MC.Simple.exists_val (h := (RankInduction₂.data (OO W) D.K n).toRingHom) (s := (G.f.comp G.s).toRingHom) s₀ q reg
  obtain ⟨ρ, small, rep, -⟩ := exists_rep G.lift (le_sup_right.trans τ.le.le) τ.ne (𝔬.kind W d)
  obtain ⟨Θ, as, e⟩ := M s₀ G.R _ (G.f.comp G.P) θ _ ‹_› (G.lift.map G.f) pl v (rep.map G.f) _ dp.le (small.mono τ.le'.le).tame
  obtain ⟨σ, lσ, rfl⟩ := G.univ z (ge.trans hz)
  obtain ⟨θ', e', d₁, d₂⟩ := descend (small.mono τ.le'.le) G.fin G.inj σ (θ := θ₀) (a := G.s (plainToLadder _ D n (a 1))) (by rw [eq]; exact ne) as fun c => by
    rw [e, e₀]
    exact val_eq line (v.restrict s₀ l₁ l₂ (si _ _ _ icc (q'.comap _))) (central X 𝔬 d dp.le c) (th _ (Subring.subset_closure (.inl (mem c)))).2
  have : IsLocalHom σ.toRingHom := ⟨lσ.1⟩
  exact has_of_dvd sm loc fit (small.map σ.toRingHom) (rep.map σ) d₁ d₂ hx (a := a 1) (by rw [hx]; exact ne) fun c => by
    rw [hx, ← e', e₀]; exact congrArg σ (eq _).symm

end ArtinAllFields.EF.Rat
