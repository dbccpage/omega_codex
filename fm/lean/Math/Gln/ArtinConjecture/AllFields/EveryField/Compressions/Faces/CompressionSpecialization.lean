import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomialHartogs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.CoefficientPolynomials
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.RegularCompressions.ThetaValues
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lift
noncomputable section
namespace ArtinAllFields.EF.Rat.CompressionFaces
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b b' m : ℕ} {S T : D.K.Lev} {X : Ctx W A}
  {𝔭 J : Ideal (PlainUniversalRingEmpty (OO W) D n)}
variable {U Q K : Type} [CommRing U] [CommRing Q] [Field K]

section
open CategoryTheory
theorem vec_proj {Y : ArtinAllFields.OperatorCalculus.Cx Q} {j} {M : Type*} [Ring M] (f : M → (Y ⟶ Y)) (hf : ∃ F : M →+* End Y, ⇑F = f) {c : RankInduction₂.Vec Y j} (d : RankInduction₂.Vec Y j) {e : M →₀ Q}
    (h : c.IsProj (Finsupp.linearCombination Q f e)) : ∑ x : e.support, e x * c.val (f x) = 1 ∧
    ∀ T, (∑ x : e.support, e x * d.val (f x)) * c.val (f T) = ∑ x : e.support, ∑ y : e.support, e x * e y * d.val (f (x * T * y)) := by
  have mul (a b) : f (a * b) = f b ≫ f a := by obtain ⟨F, rfl⟩ := hf; exact F.map_mul a b
  have V (c : RankInduction₂.Vec Y j) (g : e.support → (Y ⟶ Y)) : ∑ x : e.support, e x * c.val (g x) = c.val (∑ x : e.support, e x • g x) := by
    let L : (Y ⟶ Y) →ₗ[Q] Q := ⟨⟨c.val, fun _ _ => by simp [RankInduction₂.Vec.val]⟩, fun _ _ => by simp [RankInduction₂.Vec.val]⟩
    exact ((map_sum L _ _).trans (Finset.sum_congr rfl fun _ _ => L.map_smul _ _)).symm
  rw [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_coe_sort] at h
  simp only [mul_assoc (G := Q), ← Finset.mul_sum, V]
  have k (T) : ∑ x : e.support, e x • ∑ y : e.support, e y • f (x * T * y) = ((∑ x : e.support, e x • f x) ≫ f T) ≫ ∑ x : e.support, e x • f x := by
    simp only [Preadditive.comp_sum, Linear.comp_smul]; simp only [Preadditive.sum_comp, Linear.smul_comp, mul, Category.assoc]
  simp only [k]
  generalize ∑ x : e.support, e x • f x = E at h
  refine ⟨(InductionComplexes.proj_pair h c.cyc c.cocyc).trans (by simp [c.one]), fun T => ?_⟩
  have a : d.val E = _ := InductionComplexes.proj_pair h d.cyc d.cocyc
  have b : d.val ((E ≫ f T) ≫ E) = _ := InductionComplexes.proj_pair h (InductionComplexes.cyc d (E ≫ f T)) d.cocyc
  have i : c.ℓ (((E ≫ f T).f j).hom d.v) = _ * c.val (f T) := InductionComplexes.proj_pair h d.cyc (InductionComplexes.cocyc c (f T))
  rw [a, b, i]; ring
end

variable (X b) in
structure IsTh (s : PlainUniversalRingEmpty (OO W) D n →+* K) (v : X.Ops n S → K) : Prop where
  eq : ∀ T ∈ X.polys n S, ∀ a u, (X.𝔱.fr n S).ThU (X.Y n b S) T (plainToLadder _ D n a) (plainToLadder _ D n u) → s u * v T = s a

variable (X b m) in
structure Special (x : PlainUniversalRingEmpty (OO W) D n →+* Q) (ε : Q →+* K) (v : X.Ops n S → Q) : Prop where
  th : IsTh b X (ε.comp x) (ε ∘ v)
  kills : ∀ F : X.Poly n S, (∀ γ : X.Gen n b m S, Kills γ.x (γ.val ·.1) F) → Kills x (v ·.1) F

variable (X n b S) in
structure High : Prop where
  unob : IsUnobstructed₃ (X.𝔜.pt 0 n) S
  line : (X.𝔱.fr n S).IsLine X.𝔱.𝔫 (RankInduction₂.hecke (X.Y n b S))
  letter : ∀ T ∈ X.Z n S, (X.𝔱.fr n S).IsLetter T
  gen : Nonempty (X.Gen n b 1 S)
  comp : ∀ m > 0, ∀ a : X.OperatorForm n S, X.FormAt b m (X.B.P 0 n b S) a → ∃ γ : X.Gen n b m S, ∀ T ∈ X.polys n S,
    γ.x (a T) = γ.x (a 1) * γ.val T ∧ (X.𝔱.fr n S).ThU (X.Y n b S) T (plainToLadder _ D n (a T)) (plainToLadder _ D n (a 1))
  ribbonData : IsRibbon (uS (OO W) D.K n).w (galois X.V (X.𝔜.pt 0 n) b S) (X.Y n b S)
  plain : ∀ m, X.C n b m S = (galois X.V (X.𝔜.pt 0 n) b S m).comap (plainToLadder _ D n)
  into : ∀ m, X.𝔱.families X.𝔜 0 n b S m ≤ RankInduction₂.hecke (galois X.V (X.𝔜.pt 0 n) b S m)

theorem isHigh (ok : X.Ok) (s : IsSeg D 0 n b) : ∀ᶠ S in high A, High n b S X := by
  filter_upwards [high_le (X.𝔜.base 0 n).eventually_isUnobstructed, ok.line 0 n b, ok.letter n, ok.nonempty_gen s, ok.form_comp s, ok.ribbon s, ok.into s] with S U L l g c r i
  exact ⟨U, L, l, g 1 one_pos, c, ok.loc.ribbon U s.le, fun m => (r.2 m).2.1, i⟩

theorem gen_ker (γ : X.Gen n b m S) : RingHom.ker ((residue γ.R).comp γ.x) = X.PlainLocus n b S := by rw [← RingHom.comap_ker, ker_residue, γ.pt]
theorem exists_frac {J : Ideal U} (t : FractionRing (U ⧸ J)) : ∃ x y, IsUnit (RankInduction₂.gen J y) ∧ RankInduction₂.gen J y * t = RankInduction₂.gen J x := by
  obtain ⟨⟨⟨x⟩, ⟨y⟩, h⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (U ⧸ J)) t
  exact ⟨x, y, IsLocalization.map_units (FractionRing (U ⧸ J)) ⟨_, h⟩, (mul_comm _ _).trans e⟩

namespace High
variable (H : High n b S X)
include H

theorem isTh (γ : X.Gen n b m S) : IsTh b X ((residue γ.R).comp γ.x) (residue γ.R ∘ γ.val) := by
  have d (r) : plainToLadder (OO W) D n (plainDataHom _ D n r) = RankInduction₂.data _ _ n r := DFunLike.congr_fun JetLifting.plainToLadder_data r
  have k (r) : (residue γ.R).comp γ.x r = 0 ↔ plainToLadder _ D n r ∈ X.Y n b S := SetLike.ext_iff.1 (gen_ker γ) r
  have o := γ.comp.ord
  rw [← RingHom.comp_assoc] at o
  generalize (residue γ.R).comp γ.x = s at k o
  obtain ⟨φ, e⟩ := ParallelLoci.RegularCompressions.exists_gen (g := s.comp (plainDataHom (OO W) D n).toRingHom) (J := RankInduction₂.hecke (X.Y n b S))
    (Ideal.ext fun r => (k (plainDataHom _ D n r)).trans (by rw [d]; rfl))
  rw [← e] at o
  rw [H.line.unique φ o]
  have e (r) : φ (RankInduction₂.gen _ r) = s (plainDataHom _ D n r) := RingHom.congr_fun e r
  refine ⟨fun T _ a u h => ?_⟩
  obtain ⟨x, y, un, th⟩ := exists_frac ((X.𝔱.fr n S).theta (RankInduction₂.hecke (X.Y n b S)) T)
  have z := (k (a * plainDataHom _ D n y - plainDataHom _ D n x * u)).2 (by rw [map_sub, map_mul, map_mul, d, d]; exact h x y th)
  have th := congrArg φ th
  rw [φ.map_mul, e, e] at th
  rw [s.map_sub, s.map_mul, s.map_mul] at z
  exact (e y ▸ un.map φ : IsUnit (s (plainDataHom _ D n y))).mul_left_cancel (by rw [Function.comp_apply]; linear_combination s u * th - z)

theorem special (γ : X.Gen n b m S) {y : PlainUniversalRingEmpty (OO W) D n →+* U} {j : U →+* γ.R} (inj : Function.Injective j) (ex : γ.x = j.comp y) {c} (ev : γ.val = j ∘ c) {τ g}
    (has : (X.𝔱.fr n S).Has τ g c) (i : U →+* Q) (ε : Q →+* K) [IsLocalHom ε] {e v} (o : (X.𝔱.fr n S).CutsOutRankOneEigenmodule τ (i.comp g) e v) (su : ∀ T ∈ e.support, T ∈ X.polys n S)
    (nil : ∀ a b, residue _ (j a) = residue _ (j b) → ε (i a) = ε (i b)) (res : ∀ T ∈ X.polys n S, ε (i (c T)) = ε (v T)) : Special b m X (i.comp y) ε v := by
  refine ⟨⟨fun T hT a u h => ?_⟩, fun F h => ?_⟩
  · have := (H.isTh γ).eq T hT a u h
    have k := nil (y u * c T) (y a)
    simp only [RingHom.map_mul, res T hT] at k
    rw [ex, ev] at this
    exact k this
  obtain ⟨-, a, pr, ha⟩ := o
  obtain ⟨-, d, hd⟩ := has.map i
  obtain ⟨one, k⟩ := vec_proj _ ((X.𝔱.fr n S).exists_opHom τ _) d pr
  simp only [ha, hd] at one k
  have h := h γ
  rw [ex, ev] at h
  refine ((Kills.of_map (v := fun T : X.polys n S => c T.1) inj h).map i).of_sum (fun x : e.support => e x) (fun x => ⟨x.1, su _ x.2⟩) (.of_map ε _ ?_) fun T => k T.1
  convert (one ▸ isUnit_one : IsUnit (∑ x : e.support, e x * v x)).map ε using 1
  simp only [map_sum, ε.map_mul]
  exact Finset.sum_congr rfl fun x _ => congrArg _ (res _ (su _ x.2))

variable (sm : X.Smooth n b S 𝔭) (pos : 0 < m) {g F : X.Poly n S} {a : X.OperatorForm n S} (f : X.IsForm b m 𝔭 g a) {x : PlainUniversalRingEmpty (OO W) D n →+* Q} {ε : Q →+* K} {v : X.Ops n S → Q}
include sm pos f

theorem thU {T} (h : T ∈ X.polys n S) : (X.𝔱.fr n S).ThU (X.Y n b S) T (plainToLadder _ D n (a T)) (plainToLadder _ D n (a 1)) :=
  (H.comp m pos a ⟨g, f.mono sm.ge⟩).elim fun _ k => (k T h).2

theorem num (h : IsTh b X (ε.comp x) (ε ∘ v)) (F : X.Poly n S) : ε (x (a 1)) * ε (lin x (v ·.1) F) = ε (x (lin (.id _) (a ·.1) F)) := by
  rw [map_lin]; exact lin_num (x := ε.comp x) (t := fun T : X.polys n S => a T.1) (fun T => h.eq _ T.2 _ _ (H.thU sm pos f T.2)) F

theorem unitAt_iff : X.UnitAt b 𝔭 F ↔ lin (.id _) (a ·.1) F ∉ overK 𝔭 := by
  have k (γ : X.Gen n b 1 S) : _ * residue _ (γ.ev F) = _ := H.num sm pos f (H.isTh γ) F
  generalize lin (.id _) (a ·.1) F = t at k
  have q : (overK 𝔭).IsPrime := sm.prime.comap _
  simp only [Ctx.UnitAt, ← residue_eq_zero_iff, RingHom.map_sub, RingHom.map_mul]
  refine ⟨fun ⟨u, _, v, hv, h⟩ z => ?_, fun h => ⟨_, f.one, _, h, fun γ => sub_eq_zero.2 (k γ)⟩⟩
  obtain ⟨γ⟩ := H.gen
  refine q.mul_notMem hv f.one (((overK 𝔭).sub_mem_iff_left (Ideal.mul_mem_left _ u z)).1 (sm.reg.le ((gen_ker γ).le ?_)))
  simp only [RingHom.mem_ker, RingHom.map_sub, RingHom.map_mul, RingHom.comp_apply]
  linear_combination residue _ (γ.x u) * k γ - residue _ (γ.x (a 1)) * h γ

variable [IsLocalHom ε] (le : RingHom.ker (ε.comp x) ≤ overK 𝔭)
include le
theorem unit (h : IsTh b X (ε.comp x) (ε ∘ v)) : IsUnit (lin x (v ·.1) g) := .of_map ε _ <| Ne.isUnit fun z =>
  (H.unitAt_iff sm pos f).1 f.unit (le ((H.num sm pos f h g).symm.trans (mul_eq_zero_of_right _ z)))

theorem form (h : Special b m X x ε v) :
    (∀ T : X.polys n S, Kills x (v ·.1) (a 1 • (g * .single T 1 * g) - a T.1 • (g * g))) ∧ IsUnit (lin x (v ·.1) (g * g)) := by
  refine ⟨fun T => h.kills _ fun γ => kills_thin (H.unit sm pos f ((gen_ker γ).trans_le sm.reg.le) (H.isTh γ)) (f.thin γ) (f.eq γ T), .of_map ε _ ?_⟩
  have u := (H.unit sm pos f le h.th).map ε
  rw [map_lin, lin_mul, ← map_lin]
  · exact u.mul u
  intro T T'
  have t := H.thU sm pos f T.2; have t' := H.thU sm pos f T'.2
  have := ParallelLoci.RegularCompressions.thetaValue_mul H.ribbonData.prime H.line H.letter T'.2 t t'
  rw [← map_mul, ← map_mul] at this
  have := h.th.eq _ (mul_mem T.2 T'.2) _ _ this
  rw [RingHom.map_mul, RingHom.map_mul, ← h.th.eq _ T.2 _ _ t, ← h.th.eq _ T'.2 _ _ t', mul_mul_mul_comm] at this
  exact mul_left_cancel₀ (mul_self_ne_zero.2 fun z => f.one (le z)) this
end High

end ArtinAllFields.EF.Rat.CompressionFaces
