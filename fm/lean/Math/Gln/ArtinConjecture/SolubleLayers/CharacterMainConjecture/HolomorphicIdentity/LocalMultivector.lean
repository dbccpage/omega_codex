import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.IwasawaFunctions
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Wedge
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.BoundedExponentials
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Main
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity.IwasawaFunctions₂
open Filter Lines
open PadicHodge (Qp Γ epsL)
open scoped SpreadingBranches

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T : Set (Place p)} {F : Z.Flip B} {τ : GQ}
  {χ ψ : Z.Twist K} {σ O : Type} [Fintype σ] [CommRing O] {fr : Frame (.flip F τ) K} {i : Fin fr.n} {z : P.Roots p}
open Loc Matrix
scoped instance : DecidableEq (𝔾 p) := fun _ _ => Classical.propDecidable _
local notation "ιC" => algebraMap ℂ_[p] (𝕌 p)

variable (T F τ ψ O) in
structure Germ where
  level : IsLevel K T
  fixed : IsFixedField K.toSubgroup
  self : ψ ∈ hyper T F τ ψ
  val : hyper T F τ ψ → O →+* 𝕌 p
  x : O →+* Qp p
  j : Iwasawa ℤ_[p] (Cl K.toSubgroup T) →+* O
  hx : ∀ a, emb (x a) = val ⟨ψ, self⟩ a
  hj : ∀ χ a, val χ (j a) = emb (evalAlgebraic T χ.1 a)
  zero : ∀ a, (∀ χ, val χ a = 0) → a = 0
  lift : ∀ y ∈ nice T F.mix (hyper T F τ ψ), ∀ q, y ψ = emb q → ∃ a, x a = q ∧ ∀ χ, val χ a = y χ
  isNice : ∀ a, ∃ y : nice T F.mix (hyper T F τ ψ), ∀ χ : hyper T F τ ψ, atPt χ.1 y = val χ a

theorem exists_germ (hT : IsLevel K T) (fixed : IsFixedField K.toSubgroup) (pt : IsPt T ψ) : ∃ (O : Type) (_ : CommRing O), Nonempty (Germ T F τ ψ O) := by
  have self : ψ ∈ hyper T F τ ψ := ⟨pt, fun _ _ => rfl⟩
  obtain ⟨O, h⟩ : ∃ O : Subring ((hyper T F τ ψ → 𝕌 p) × Qp p), ∀ a, a ∈ O ↔ emb a.2 = a.1 ⟨ψ, self⟩ ∧
      ∃ y : nice T F.mix (hyper T F τ ψ), (fun χ : hyper T F τ ψ => atPt χ.1 y) = a.1 :=
    ⟨(emb.comp (.snd _ _)).eqLocus ((Pi.evalRingHom (fun _ : hyper T F τ ψ => 𝕌 p) ⟨ψ, self⟩).comp (.fst _ _)) ⊓
      (RingHom.pi fun χ : hyper T F τ ψ => atPt (O := nice T F.mix (hyper T F τ ψ)) χ.1).range.comap (.fst _ _), fun _ => .rfl⟩
  exact ⟨O, inferInstance, hT, fixed, self, fun χ => ((Pi.evalRingHom _ χ).comp (.fst _ _)).comp O.subtype, (RingHom.snd _ _).comp O.subtype,
    ((RingHom.pi fun χ : hyper T F τ ψ => emb.comp (evalAlgebraic T χ.1).toRingHom).prod (evalAlgebraic T ψ).toRingHom).codRestrict O fun a =>
      (h _).2 ⟨rfl, ⟨_, bounded_le_nice (fun _ => And.left) (toBoundedFunctions hT a).2⟩, funext fun χ => (emb_evalAlgebraic hT χ.2.1 a).symm⟩, fun a => ((h _).1 a.2).1, fun _ _ => rfl,
    fun a z => Subtype.ext (Prod.ext (funext z) ((map_eq_zero emb).1 (((h _).1 a.2).1.trans (z _)))),
    fun y m q e => ⟨⟨(fun χ => y χ, q), (h _).2 ⟨e.symm, ⟨y, m⟩, rfl⟩⟩, rfl, fun _ => rfl⟩, fun a => ((h _).1 a.2).2.imp fun _ => congrFun⟩

variable (T F τ ψ) in
def mult : Submonoid (hyper T F τ ψ → 𝕌 p) where
  carrier := {e | ∃ y : nice T F.mix (hyper T F τ ψ), atPt ψ y ≠ 0 ∧ ∀ χ, e χ = atPt χ.1 y}
  one_mem' := ⟨1, one_ne_zero, fun _ => rfl⟩
  mul_mem' := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a * b, mul_ne_zero h.1 k.1, fun χ => congrArg₂ (· * ·) (h.2 χ) (k.2 χ)⟩

theorem const_mem {c : 𝕌 p} (h : c ≠ 0) : (fun _ => c) ∈ mult T F τ ψ := ⟨algebraMap _ _ c, h, fun _ => rfl⟩

variable (T ψ fr) in
structure CritPt where
  χ : hyper T F τ ψ
  k : GQ → ℤ
  S : ℕ → Set QPlace
  X : ℕ → GQ → ℂ_[p]
  crit : (Typ.flip F τ).Crit k
  seq : IsAlgSeq B T χ.1 k S X
  bk : fr.BK .univ χ 0

variable (fr i) in
abbrev Fib := {j // fr.base j = fr.base i}

namespace CritPt
variable (y : CritPt T ψ fr)
def value (I : Set QPlace) (m : ℕ) := (Typ.flip F τ).val (fixedGrp K) (y.S m) I (y.X m)
def fac (i : Fin fr.n) : ℂ_[p] := (-y.k (toAbsoluteGalois p (B.dec 1 (fr.s i) * fr.base i))).toNat.factorial
def star (z : P.Roots p) (h : Fib fr i → Γ p → Qp p) : 𝕌 p := ιC (of fun a b : Fib fr i => y.fac a.1 * expStar z (fr.loc y.χ i) (fr.s a) (h b)).det
def Gam (i : Fin fr.n) (γ : ℂ_[p]) : Prop := letI v := B.inducedPlace (toAbsoluteGalois p (fr.base i))
  γ ≠ 0 ∧ ∀ᶠ m in NatHyperfilter, ∀ I, Z.IsFinitePlaceSet (fixedGrp K) I → (∀ v ∈ I, v.char = p) → (v ∈ I ↔ v ∈ B.P false) → y.value (I ∪ Z.primeOf (fixedGrp K) v) m = γ * y.value I m
theorem wt (fixed : IsFixedField K.toSubgroup) {s} {n : ℤ} (h : P.wt (fr.loc y.χ i) s = n) : y.k (toAbsoluteGalois p (B.dec 1 s * fr.base i)) = n :=
  Int.cast_injective (α := Qp p) (by rw [← h, wt_frame fixed, IsAlgPt.wt fixed ⟨_, _, y.seq⟩])
end CritPt

variable (G : Germ T F τ ψ O) (D : Pres T fr i)

variable (fr ψ i) in
def IsEps : Prop := Set.EqOn (fr.loc ψ i) epsL (fr.H i)

variable (z) in
structure IsRows (c : Option (Fib fr i) → Fin ((fr.H i).index + 2) → O) (α β : O) : Prop where
  cut : ∀ h ∈ Z1 fr ψ i, h ∈ fr.sub (B.P false) ψ i ↔ ∀ j, (j = none → IsEps ψ fr i) → (G.x ∘ c j ⬝ᵥ fun k => h (D.x k)) = 0
  cyc : ∀ j, (G.x ∘ c j ⬝ᵥ fun k => fr.loc ψ i (D.x k) - 1) = 0
  unit : ¬ IsEps ψ fr i → G.x α ≠ 0
  rel : IsEps ψ fr i → G.x β ≠ 0 ∧ (∃ a : Fib fr i → O, α • c none + ∑ j, a j • c (some j) = β • G.j ∘ D.r) ∧ ∀ χ, G.val χ α = 0 → IsEps χ.1 fr i
  eq : ∃ e₁ ∈ mult T F τ ψ, ∃ e₂ ∈ mult T F τ ψ, ∃ (u : AddChar (GQ → ℤ) (𝕌 p)) (μ : Polynomial (boundedHolomorphicSubalgebra₂ K T)), μ.Monic ∧ ∀ y : CritPt T ψ fr,
    ∃ γ δ, Root (atPt y.χ.1) μ δ ∧ y.Gam i γ ∧ ∀ h : Fib fr i → _, (∀ l, h l ∈ Z1 fr y.χ i) →
      e₁ y.χ * ιC γ * (of fun j l => G.val y.χ ∘ c (some j) ⬝ᵥ fun k => emb (h l (D.x k))).det = u y.k * δ * e₂ y.χ * G.val y.χ α * y.star z h

theorem Germ.xj (a) : G.x (G.j a) = evalAlgebraic T ψ a := emb.injective (by rw [G.hx, G.hj])

theorem Germ.mem {a} (h : G.x a ≠ 0) : (G.val · a) ∈ mult T F τ ψ :=
  (G.isNice a).imp fun _ e => ⟨by rwa [e ⟨ψ, G.self⟩, ← G.hx, map_ne_zero], fun χ => (e χ).symm⟩

theorem root_one {R κ : Type} [CommRing R] [Field κ] (φ : R →+* κ) : Root φ (.X - .C 1) 1 := by simp [Root]

theorem exists_one (R κ : Type) [CommRing R] [Field κ] : ∃ μ : Polynomial R, μ.Monic ∧ ∀ φ : R →+* κ, Root φ μ 1 := ⟨_, Polynomial.monic_X_sub_C 1, root_one⟩

theorem place_above {X} : fr.place i ∈ above p X ↔ B.inducedPlace (toAbsoluteGalois p (fr.base i)) ∈ X := by rw [Frame.place, base_mem_above]

theorem eps_eq (g : Γ p) : algebraMap ℤ_[p] (Qp p) (eps p (decAt B (fr.base i) g)) = epsL g := by simp [decAt, B.eps_dec]; rfl

theorem r_zero (hT : IsLevel K T) (pt : IsPt T χ) : (∀ k, evalAlgebraic T χ (D.r k) = 0) ↔ IsEps χ fr i := by
  have := congr($D.span ≤ RingHom.ker (evalAlgebraic T χ)).to_iff
  simp only [Ideal.span_le, Set.range_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub, evalAlgebraic_of hT pt, AlgHom.commutes, eps_eq, sub_eq_zero, Units.val_inj] at this
  exact this.trans Subtype.forall

theorem cob_mem : (fun g => (fr.loc χ i g).1 - 1) ∈ P.B1 (fr.H i) (P.ofChar (fr.loc χ i)) := ⟨1, fun _ _ => congrArg (· - 1) (mul_one _).symm⟩

variable (i) in
theorem exists_pi (γ : Z.Coords K σ) : ∃ π, P.IsHom (fr.H i) π ∧ (∀ χ (ξ : P.Chars p σ), fr.loc χ i * P.along π ξ = fr.loc (χ * ξ.comp γ) i) ∧
    ∀ {T N}, fr.place i ∈ N → Z.UnrOut (T \ N) γ → ∀ g ∈ fr.H i, PadicHodge.Deg g 0 0 → π g = 0 := by
  obtain ⟨κ, hκ, e⟩ : ∃ κ : fr.H i →ₜ* K.toSubgroup, (∀ g : fr.H i, inK _ (decAt B (fr.base i) g) = κ g) ∧ ∀ g, (κ g).1 = decAt B (fr.base i) g :=
    ⟨⟨(Subgroup.inclusion inf_le_right).comp (toLoc fr i), (toLoc_cont fr i).subtype_val.subtype_mk _⟩, fun _ => inK_of_mem _, fun _ => rfl⟩
  refine ⟨fun g => (γ (inK _ (decAt B (fr.base i) g))).toAdd, ⟨fun a x b y => ?_, continuousOn_iff_continuous_restrict.2
    ((γ.comp κ).continuous.congr fun g => congrArg γ (hκ g).symm)⟩, fun _ _ => rfl, fun m u g h d => u _ (·.2 m) _ ?_⟩
  · have := map_mul γ (κ ⟨a, x⟩) (κ ⟨b, y⟩)
    rwa [← map_mul κ, ← hκ, ← hκ, ← hκ] at this
  · rw [hκ ⟨g, h⟩, e, Frame.place, Place.mem_I_smul]; simpa [decAt, mul_assoc, B.dec_mem_I] using d

theorem mem_Z (hT : IsLevel K T) (pt : IsPt T χ) {v} (h : evalAlgebraic T χ ∘ D.r ⬝ᵥ v = 0) : (fun g => evalAlgebraic T χ ∘ D.u g ⬝ᵥ v) ∈ Z1 fr χ i := by
  have e (k) : evalAlgebraic T χ ∘ D.u (D.x k) ⬝ᵥ v = v k := by simp [D.u_x, dotProduct, Pi.single_apply]
  rw [Z1, D.iff χ pt (evalAlgebraic T χ) (emb_evalAlgebraic hT pt)]; simp only [e]; exact ⟨h, fun _ _ => rfl⟩

theorem iotaC_toCp_eq_emb (a : Qp p) : ιC (P.toPadicComplex₂ a) = emb a := rfl

theorem up_hol {X Y : Set (P.Chars p σ)} {y} (h : P.HolOn X y) (le : Y ⊆ X) : P.HolOn Y fun ξ => ιC (y ξ) :=
  Spread.map_mem_hol (⟨ιC, fun _ => rfl⟩ : ℂ_[p] →ₐ[Qp p] 𝕌 p) (norm_algebraMap' _) h le

theorem up_bd {y} (h : y ∈ P.DeRhamPeriods₂.HolExp.bd p σ) : (fun ξ => ιC (y ξ)) ∈ boundedSeriesFunctions p σ := h.elim fun a h =>
  ⟨a.map ιC, h.1.imp fun _ k m => (norm_algebraMap' _ _).trans_le (k m), fun ξ => (congrArg ιC (h.2 ξ)).trans
    (Spread.ev_map (⟨ιC, fun _ => rfl⟩ : ℂ_[p] →ₐ[Qp p] 𝕌 p) (norm_algebraMap' _) (.inl inferInstance)).symm⟩

variable (mix : fr.place i ∈ F.mix) (ht : (Typ.flip F τ).Good) (hK : (Typ.flip F τ).Over K)
include mix

theorem star_nice (hT : IsLevel K T) {s} {n : ℕ} (w : ∀ χ ∈ hyper T F τ ψ, P.wt (fr.loc χ i) s = -n) {v} (h : D.r ⬝ᵥ v = 0) :
    (fun χ => ιC (expStar z (fr.loc χ i) s fun g => evalAlgebraic T χ (D.u g ⬝ᵥ v))) ∈ nice T F.mix (hyper T F τ ψ) := by
  have fam {χ} (pt : IsPt T χ) {σ : Type} [Fintype σ] {γ : Z.Coords K σ} (u : Z.UnrOut T γ) {π}
      (e : ∀ ξ : P.Chars p σ, fr.loc χ i * P.along π ξ = fr.loc (χ * ξ.comp γ) i) :
      P.IsFamily (fr.H i) π (P.ofChar (fr.loc χ i)) fun ξ g => evalAlgebraic T (χ * ξ.comp γ) (D.u g ⬝ᵥ v) := by
    refine ⟨fun ξ => ?_, fun g _ φ => ?_⟩
    · rw [show P.twist (P.ofChar (fr.loc χ i)) (P.along π ξ) = P.ofChar (fr.loc χ i * P.along π ξ) from
        funext fun g => by simp [P.twist, P.ofChar, smul_smul, mul_comm], e]
      have d (a) : evalAlgebraic T (χ * ξ.comp γ) (a ⬝ᵥ v) = _ := (evalAlgebraic T _).toRingHom.map_dotProduct _ _
      simp only [d]; exact mem_Z D hT (isPt_tw hT pt u ξ) ((d _).symm.trans (by rw [h, map_zero]))
    obtain ⟨b, E, _, m, ⟨M, hM⟩, e⟩ := isIwasawa hT pt u (D.u g ⬝ᵥ v)
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) (φ 1))
    exact ⟨φ 1 • b, .adjoin _ {φ 1} ⊔ E, inferInstance, fun n => mul_mem (SetLike.le_def.1 le_sup_left (IntermediateField.mem_adjoin_simple_self _ _))
      (SetLike.le_def.1 le_sup_right (m n)), ⟨_, fun n => norm_mul_le_of_le le_rfl (hM n)⟩,
      funext fun ξ => by rw [P.Disc.ev_smul, ← e, mul_comm (φ 1), ← smul_eq_mul _ (φ 1), ← φ.map_smul]; simp⟩
  refine ⟨fun χ m σ _ γ u => ?_, fun χ m σ _ γ u => ?_⟩ <;> obtain ⟨π, hπ, e, unr⟩ := exists_pi i γ <;> simp only [← e]
  · exact up_hol (holOn_expStar (j := n) z B.odd (isOpen_H fr i) (isChar fr χ i) hπ (fam m.1 u (e χ))) fun ξ m => (congrArg (P.wt · s) (e χ ξ)).trans (w _ m)
  · exact up_bd (bd_expStar z B.odd (isOpen_H fr i) (isChar fr χ i) hπ (unr mix u) (w χ m) (fam m.1 (u.mono Set.diff_subset) (e χ)))

theorem exists_exp {s c₀ Ω₀} {n : ℕ} (w : ∀ χ ∈ hyper T F τ ψ, P.wt (fr.loc χ i) s = n + 1) (h₀ : IsExpAt z (fr.H i) (fr.loc ψ i) s c₀ Ω₀) :
    ∃ V : fr.H i → O, ∃ e ∈ mult T F τ ψ, (∀ g, G.x (V g) = c₀ g) ∧ ∀ χ : hyper T F τ ψ, ∃ c Ω t, IsExpAt z (fr.H i) (fr.loc χ i) s c Ω ∧
      ∀ g, G.val χ (V g) = e χ / ιC Ω * emb (c g) + t * emb (fr.loc χ i g - 1 : Qp p) := by
  have ho := isOpen_H fr i
  choose! c Ω hc' at0 using show ∀ χ, (∃ c Ω, IsExpAt z (fr.H i) (fr.loc χ i) s c Ω) →
      ∃ c Ω, IsExpAt z (fr.H i) (fr.loc χ i) s c Ω ∧ (χ = ψ → c = c₀ ∧ Ω = Ω₀) from fun χ m => by
    obtain rfl | ne := eq_or_ne χ ψ
    exacts [⟨_, _, h₀, fun _ => ⟨rfl, rfl⟩⟩, by simpa [ne] using m]
  have hc (χ m) := hc' χ (exists_isExpAt z B.odd ho (isChar fr χ i) (w χ m))
  obtain ⟨rfl, rfl⟩ := at0 ψ ⟨_, _, h₀⟩ rfl
  obtain ⟨b, hb⟩ : ∃ b : Z.Twist K → Γ p → Qp p, ∀ χ g, fr.loc χ i g - 1 = b χ g := ⟨_, fun _ _ => rfl⟩
  have nb (g) : (fun χ => emb (b χ g)) ∈ nice T F.mix (hyper T F τ ψ) := by
    simp only [← hb, map_sub, map_one]; exact sub_mem (bounded_le_nice (fun _ => And.left) (apply_mem _)) (one_mem _)
  obtain ⟨g, g0⟩ : ∃ g : fr.H i, emb (b ψ g) ≠ 0 := by
    by_contra! k
    refine Nat.cast_add_one_ne_zero _ ((w ψ G.self).symm.trans (P.wt_of_finOrder ho fun g hg => ?_))
    rw [Units.val_eq_one.1 (sub_eq_zero.1 ((hb ψ g).trans ((map_eq_zero _).1 (k ⟨g, hg⟩))))]; exact .one
  have nY (x : fr.H i) : (fun χ => ιC (P.toPadicComplex₂ (b χ g * c χ x - b χ x * c χ g) / Ω χ)) ∈ nice T F.mix (hyper T F τ ψ) := by
    refine ⟨fun χ m σ _ γ u => ?_, fun χ m σ _ γ u => ?_⟩ <;> obtain ⟨π, hπ, e, unr⟩ := exists_pi i γ
    · choose a ha using show ∀ g, ∃ a, ∀ ξ : P.Chars p σ, evalAlgebraic T (χ * ξ.comp γ) a = b (χ * ξ.comp γ) g from fun g =>
        ⟨Iwasawa.of _ (toCl _ T (inK _ (decAt B (fr.base i) g))) - 1, fun ξ => by rw [map_sub, map_one, evalAlgebraic_of G.level (isPt_tw G.level m.1 u ξ), ← hb]; rfl⟩
      obtain ⟨Y, Y1, Y2⟩ := holOn_exp (s := s) (j := n) z B.odd ho (isChar fr χ i) hπ ![x, g] (fun n => isIwasawa G.level m.1 u (![a g, -a x] n))
        (fun _ => by rw [e]; simp [ha, hb]; ring)
      simp only [e] at Y1 Y2
      refine (up_hol Y1 fun ξ m => w _ m).congr fun ξ m => congrArg _ ((Y2 ξ _ _ (hc _ m)).trans (congrArg (P.toPadicComplex₂ · / _) ?_))
      simp [ha, sub_eq_add_neg]; rfl
    obtain ⟨f, bd, hf⟩ := bd_exp z B.odd ho (isChar fr χ i) hπ (unr mix u) (w χ m)
    obtain ⟨a, h1, h2⟩ := (boundedSeriesFunctions p σ).sub_mem ((boundedSeriesFunctions p σ).mul_mem ((nb g).2 χ m σ γ u) (up_bd (bd x))) ((boundedSeriesFunctions p σ).mul_mem ((nb x).2 χ m σ γ u) (up_bd (bd g)))
    refine ⟨a, h1, fun ξ => .trans ?_ (h2 ξ)⟩
    obtain ⟨c', Ω', ex, v⟩ := hf ξ
    rw [e] at ex
    obtain ⟨a, a0, eΩ, u, hu⟩ := (ex.iff z B.odd ho (isChar ..)).1 (hc' _ ⟨_, _, ex⟩)
    replace hu (g : fr.H i) : c (χ * ξ.comp γ) g = fr.loc (χ * ξ.comp γ) i g * u - u + a * c' g := eq_add_of_sub_eq (hu g g.2)
    have := (map_ne_zero emb).2 a0
    simp only [Pi.sub_apply, Pi.mul_apply, ← v _ x.2, ← v _ g.2, hu, show _ = P.toPadicComplex₂ a * _ from eΩ, ← hb, map_div₀, map_mul, map_sub, map_add, map_one, iotaC_toCp_eq_emb]
    field_simp; ring
  have Ω0 : ιC (Ω ψ) ≠ 0 := by obtain ⟨_, _, _, _, -, -, -, -, n, -⟩ := h₀; exact (map_ne_zero _).2 n
  simp only [map_div₀, map_mul, map_sub, iotaC_toCp_eq_emb] at nY
  choose V V1 V2 using fun x => G.lift _ (add_mem (Subalgebra.smul_mem _ (nY x) (ιC (Ω ψ) / emb (b ψ g))) (Subalgebra.smul_mem _ (nb x) (emb (c ψ g) / emb (b ψ g))))
    (c ψ x) (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring)
  exact ⟨V, fun χ => ιC (Ω ψ) / emb (b ψ g) * emb (b χ g), ⟨⟨_, Subalgebra.smul_mem _ (nb g) _⟩, mul_ne_zero (div_ne_zero Ω0 g0) g0, fun _ => rfl⟩, V1, fun χ =>
    ⟨_, _, (emb (c ψ g) - ιC (Ω ψ) * emb (c χ g) / ιC (Ω χ)) / emb (b ψ g), hc χ χ.2, fun x => by simp only [V2, hb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩⟩

include ht hK in
theorem rows_P (hP : fr.place i ∈ above p (B.P false)) (hyp : fr.Hyp (B.P false) ψ) (ne : ¬ IsEps ψ fr i) : ∃ c α β, IsRows z G D c α β := by
  have l := (lists fr i ht hK).2
  have ho := l.isOpen
  choose n hn using fun j : Fib fr i => (hyp i _).1 hP (l.off j)
  have w (j : Fib fr i) (χ) (m : χ ∈ hyper T F τ ψ) : P.wt (fr.loc χ i) (fr.s j) = -n j := by
    rw [← hn, wt_frame G.fixed, wt_frame G.fixed, m.2 _ (.inl ((mem_embeddings_of_mem_typ fr i _).1 hP (l.off j)))]
  obtain ⟨o, o0⟩ := not_forall.1 (mt (r_zero D G.level G.self.1).1 ne)
  obtain ⟨v, hv⟩ : ∃ v : _ → _ → _, ∀ k, v k = Pi.single k (D.r o) - Pi.single (M := fun _ => Iwasawa ℤ_[p] (Cl K.toSubgroup T)) o (D.r k) := ⟨_, fun _ => rfl⟩
  have rv (k) : D.r ⬝ᵥ v k = 0 := by simp [hv, mul_comm]
  have mem (χ : hyper T F τ ψ) (k) : (fun g => evalAlgebraic T χ.1 (D.u g ⬝ᵥ v k)) ∈ Z1 fr χ i := by
    have d (a) : evalAlgebraic T χ.1 (a ⬝ᵥ v k) = _ := (evalAlgebraic T _).toRingHom.map_dotProduct _ _
    simp only [d]; exact mem_Z D G.level χ.2.1 ((d _).symm.trans (by rw [rv, map_zero]))
  choose L Ω Ω0 L0 hL using fun j (χ : hyper T F τ ψ) => expStar_linear z B.odd ho (isChar fr χ i) (w j χ χ.2)
  replace hL (j : Fib fr i) (χ : hyper T F τ ψ) {h} (m : h ∈ Z1 fr χ i) : ιC (Ω j χ) * ιC (expStar z (fr.loc χ i) (fr.s j) h) = emb (L j χ h) := by
    rw [hL j χ h m, ← map_mul, mul_div_cancel₀ _ (Ω0 j χ)]; rfl
  replace Ω0 (j χ) := (map_ne_zero ιC).2 (Ω0 j χ)
  choose c c1 c2 using fun j k => G.lift _ (Subalgebra.smul_mem _ (star_nice (z := z) D mix G.level (w j) (rv k)) (ιC (Ω j ⟨ψ, G.self⟩))) _ (hL j ⟨ψ, G.self⟩ (mem ⟨ψ, G.self⟩ k))
  have key (j : Fib fr i) (χ : hyper T F τ ψ) {h} (m : h ∈ Z1 fr χ i) : (G.val χ ∘ c j ⬝ᵥ fun k => emb (h (D.x k))) =
      ιC (Ω j ⟨ψ, G.self⟩) * G.val χ (G.j (D.r o)) * ιC (expStar z (fr.loc χ i) (fr.s j) h) := by
    obtain ⟨e1, e2⟩ := (D.iff χ χ.2.1 (evalAlgebraic T χ.1) (emb_evalAlgebraic G.level χ.2.1) h).1 m
    have := L0 j χ (∑ k, h (D.x k) • (fun g => evalAlgebraic T χ.1 (D.u g ⬝ᵥ v k)) - evalAlgebraic T χ.1 (D.r o) • h) (mem_B1 fun g hg => by
      have : ∑ k, h (D.x k) * evalAlgebraic T χ.1 (D.u g ⬝ᵥ v k) = (evalAlgebraic T χ.1 (D.r o) • (evalAlgebraic T χ.1 ∘ D.u g) - evalAlgebraic T χ.1 (D.u g o) • (evalAlgebraic T χ.1 ∘ D.r)) ⬝ᵥ fun k => h (D.x k) :=
        Finset.sum_congr rfl fun k _ => by simp [hv]; ring
      rw [RingHom.coe_coe] at e1 e2
      simp [this, e1, ← e2 g hg])
    simp only [map_sub, map_sum, map_smul, sub_eq_zero, smul_eq_mul] at this
    refine mul_left_cancel₀ (Ω0 j χ) ?_
    rw [mul_left_comm, hL j χ m, G.hj, mul_assoc, ← map_mul, ← this, map_sum, dotProduct, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul, ← hL j χ (mem χ k), Function.comp_apply, c2, Pi.smul_apply, smul_eq_mul]; ring
  have zero (j : Fib fr i) {h} (m : h ∈ Z1 fr ψ i) : (G.x ∘ c j ⬝ᵥ fun k => h (D.x k)) = 0 ↔ expStar z (fr.loc ψ i) (fr.s j) h = 0 := by
    rw [← map_eq_zero emb, show emb _ = _ from .trans (by rw [emb.map_dotProduct (G.x ∘ c j) fun k => h (D.x k)]; simp only [Function.comp_def, G.hx]) (key j ⟨ψ, G.self⟩ m), ← G.hx, G.xj,
      mul_eq_zero_iff_left (mul_ne_zero (Ω0 _ _) ((map_ne_zero _).2 o0)), map_eq_zero]
  have m₂ : ∏ j, ((fun _ => ιC (Ω j ⟨ψ, G.self⟩) / ιC (n j).factorial) * fun χ => G.val χ (G.j (D.r o))) ∈ mult T F τ ψ :=
    Submonoid.prod_mem _ fun j _ => Submonoid.mul_mem _ (const_mem (div_ne_zero (Ω0 j ⟨ψ, G.self⟩) ((map_ne_zero ιC).2 (Nat.cast_ne_zero.2 (n j).factorial_ne_zero))))
      (G.mem ((G.xj (D.r o)).trans_ne o0))
  have gam (y : CritPt T ψ fr) : y.Gam i 1 := by
    unfold CritPt.Gam
    refine ⟨one_ne_zero, .of_forall fun m I f _ e => ?_⟩
    rw [one_mul, Set.union_eq_left.2]; rintro _ ⟨g, m, rfl⟩; exact f.stable g m _ (e.2 (place_above.1 hP))
  refine ⟨Option.elim' 0 c, 1, 0, fun h m => ?_, Option.forall.2 ⟨Finset.sum_eq_zero fun _ _ => mul_eq_zero_of_left G.x.map_zero _, fun j => ?_⟩,
    fun _ => G.x.map_one.trans_ne one_ne_zero, fun h => (ne h).elim, ?_⟩
  · rw [Frame.sub, if_pos hP]
    refine ⟨fun k => Option.rec (fun e => (ne (e rfl)).elim) fun j _ => (zero j m).2 (k.2 z _ (l.off j)), fun k => ⟨m, fun z' s n => ?_⟩⟩
    obtain ⟨j, g, hg, rfl⟩ := l.surj s n
    have := (isExpStar_iff z B.odd ho (isChar fr ψ i) (hn j) m).2 ((zero j m).1 (k (some j) nofun))
    rw [expStar_mul z' B.odd ho (isChar fr ψ i) (hn j) m hg, (isExpStar_iff z' B.odd ho (isChar fr ψ i) (hn j) m).1 (star_indep z' this)]; simp
  · have m := B1_le (isChar fr ψ i) cob_mem
    have := hL j ⟨ψ, G.self⟩ m
    rw [L0 j ⟨ψ, G.self⟩ _ (cob_mem (χ := ψ)), map_zero, mul_eq_zero_iff_left (Ω0 _ _), map_eq_zero] at this
    exact (zero j m).2 this
  obtain ⟨μ, mon, root⟩ := exists_one (boundedHolomorphicSubalgebra₂ K T) (𝕌 p)
  refine ⟨1, one_mem _, _, m₂, 1, μ, mon, fun y => ?_⟩
  refine ⟨1, 1, root _, gam y, fun h m => ?_⟩
  simp only [Pi.one_apply, map_one, AddChar.one_apply, one_mul, mul_one, Finset.prod_apply, CritPt.star, RingHom.map_det, ← det_mul_column]
  refine congrArg det (ext fun j k => (key j y.χ (m k)).trans ?_)
  have : y.fac j.1 = (n j).factorial := by rw [CritPt.fac, j.2, y.wt G.fixed (n := -n j) (by simpa using w j _ y.χ.2)]; simp
  have ne := (map_ne_zero ιC).2 (Nat.cast_ne_zero.2 (n j).factorial_ne_zero)
  simp only [of_apply, RingHom.mapMatrix_apply, map_apply, Pi.mul_apply, map_mul, this]; field_simp

end ArtinSoluble.C.Mix.HolomorphicIdentity.IwasawaFunctions₂
