import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Edge.Algebra
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ZetaAlphabetDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.LValues
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Laws
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Core.MemberSystems
noncomputable section
namespace ArtinAllFields.EF.MC
open ArtinSoluble.CA IsLocalRing RankInduction₂ RankInduction₂.Purity₃
open Gal (wildLev)
open Pat (OO)
open ArtinSoluble (PComplete)
variable {p n : ℕ} [Fact p.Prime] {W B R K : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] [CommRing B] [IsCNL B] [IsDomain B]
  [CommRing R] [IsCNL R] [IsDomain R] [Field K] {D : Setting p} {S T : D.K.Lev} {𝔱 : ComplexChoices W D} {𝔶 : Ideal (𝒰 (OO W) D.K n)} {σ : B →+* R} {φ : B →+* K}

variable (𝔱) in
def OperatorMeasure.IsSheetEigenvalue (𝔷 : OperatorMeasure 𝔱.𝔫) (𝔶 : Ideal (𝒰 (OO W) D.K n)) (S : D.K.Lev) (s : 𝒰 (OO W) D.K n →+* R) (Θ : Sys D.K R) : Prop :=
  ∃ θ, IsVal (𝔱.fr n S) 𝔱.𝔫 (data (OO W) D.K n).toRingHom (Cond.locus {} 𝔶 S) s θ ∧ 𝔷.IsSys (𝔱.fr n S) θ Θ

namespace MainConjecturePropagation.EdgeProductFormula

theorem ker_gen {U : Type} [CommRing U] (J : Ideal U) : RingHom.ker (gen J) = J :=
  Ideal.ext fun _ => (IsFractionRing.to_map_eq_zero_iff (R := _ ⧸ J)).trans Ideal.Quotient.eq_zero_iff_mem

theorem eps_spec {U V k : Type} [CommRing U] [CommRing V] [Field k] (d : V →+* U) {g : U →+* k} {Y J} (e : RingHom.ker g = Y) (eJ : J = Y.comap d) {t y}
    (h : ∀ a b, gen J b * t = gen J a → g (d b) * y = g (d a)) {s : U →+* K} (le : Y ≤ RingHom.ker s) {a c} (ne : s c ≠ 0) (v : g c * y = g a) :
    s c * (Classical.epsilon fun x => ∃ a b, IsUnit (s b) ∧ (∀ a' b', gen J b' * t = gen J a' → a * d b' - d a' * b ∈ Y) ∧ s b * x = s a) = s a := by
  subst e
  have : J.IsPrime := eJ ▸ (RingHom.ker_isPrime g).comap d
  simp only [RingHom.sub_mem_ker_iff, map_mul]
  obtain ⟨a₁, c₁, u, th, e⟩ := Classical.epsilon_spec (p := fun x => ∃ a b, IsUnit (s b) ∧ (∀ a' b', gen J b' * t = gen J a' → g a * g (d b') = g (d a') * g b) ∧ s b * x = s a)
    ⟨_, a, c, ne.isUnit, fun _ _ k => by rw [← h _ _ k, ← v]; ring, mul_div_cancel₀ _ ne⟩
  obtain ⟨⟨⟨a'⟩, ⟨b'⟩, nz⟩, k⟩ := IsLocalization.surj (nonZeroDivisors (V ⧸ J)) t
  rw [mul_comm] at k
  have q := (RingHom.sub_mem_ker_iff s (x := c * a₁) (y := c₁ * a)).1 <| le <| (RingHom.sub_mem_ker_iff g).2 <|
    mul_left_cancel₀ (a := g (d b')) (fun z => nonZeroDivisors.ne_zero nz (Ideal.Quotient.eq_zero_iff_mem.2 (eJ.ge z))) <| by
      rw [map_mul, map_mul, ← v]; linear_combination g c * th a' b' k - g c * g c₁ * h a' b' k
  exact u.mul_left_cancel (by rwa [mul_left_comm, e, ← map_mul, ← map_mul])

theorem theta_rel {𝔫} {𝔣 : Frame W n S} {J} (a : MC.Simple 𝔣 𝔫 J) {g : _ →+* K} (e : RingHom.ker g = J) {val} (v : 𝔣.Has (𝔣.ord 𝔫) g val) {T} (c : Central 𝔫 T) (x y)
    (k : gen J y * 𝔣.theta J T = gen J x) : g y * val T = g x := by
  have := a.prime
  have h : 𝔣.Has (𝔣.ord 𝔫) (gen J) (𝔣.theta J) := by
    obtain ⟨_, val, ⟨ei, c, -, e⟩, -⟩ := a.on (g := gen J) (ker_gen J)
    exact Classical.epsilon_spec ⟨val, ei, c, e⟩
  have all {L : Type} [Field L] (f : _ →+* L) (q : RingHom.ker f = J) {θ} (h : 𝔣.Has (𝔣.ord 𝔫) f θ) (k : f y * θ T = f x) : g y * val T = g x :=
    MC.Simple.carry (h := .id _) (by rwa [Ideal.comap_id, q]) (a.tight e) (q.trans e.symm).le h v c k
  exact all (gen J) (ker_gen J) h k

theorem takes (𝔞 : LevelAlphabet 𝔱 S) (a : MC.Simple (𝔱.fr n S) 𝔱.𝔫 (hecke (Cond.locus {} 𝔶 S))) (inj : Function.Injective φ) {q : _ →+* B} (le : Cond.locus {} 𝔶 S ≤ RingHom.ker q) {θ}
    (v : IsVal (𝔱.fr n S) 𝔱.𝔫 (data (OO W) D.K n).toRingHom (Cond.locus {} 𝔶 S) (σ.comp q) θ) (l) (ce : Central 𝔱.𝔫 (𝔞.op n l)) :
    Takes σ φ (𝔞.val 𝔶 (φ.comp q) l) (θ (𝔞.op n l)) := by
  obtain ⟨-, k, _, g, val, e, has, fr⟩ := v
  obtain ⟨x, c, ne, u, w⟩ := fr _ ce
  exact ⟨q x, q c, ne, eps_spec (data (OO W) D.K n).toRingHom (J := hecke (Cond.locus {} 𝔶 S)) e rfl (theta_rel a (by rw [← e]; rfl) has ce) (s := φ.comp q)
    (fun r m => (congrArg φ (le m)).trans φ.map_zero) ((map_ne_zero_iff φ inj).2 (ne_zero_of_map (f := σ) ne)) u, w⟩

variable {𝔷 : ZetaOperatorFamily 𝔱} {j : 𝔷.J} {d : Bool}

theorem takes_sys (a : MC.Simple (𝔱.fr n S) 𝔱.𝔫 (hecke (Cond.locus {} 𝔶 S))) (inj : Function.Injective φ) {q : _ →+* B} (le : Cond.locus {} 𝔶 S ≤ RingHom.ker q) {Θ}
    (h : (cond d (𝔷.𝔬 j).patchedTheta.dual (𝔷.𝔬 j).patchedTheta).IsSheetEigenvalue 𝔱 𝔶 S (σ.comp q) Θ) (c ok) : Takes σ φ ((𝔷.zetaAlphabet false S).val 𝔶 (φ.comp q) ⟨((some j, d), c), ok⟩) (c.of Θ) := by
  obtain ⟨θ, v, sy⟩ := h
  have t : c.Terms (ZetaOperatorFamily.terms c) := have t := Classical.epsilon_spec (MC.ThetaCoefficientIndex.exists_terms D.fixed_K { c with k := 0 }); ⟨t.1, fun _ => rfl, t.3⟩
  have sq := (𝔷.𝔬 j).isSeq ok.le t
  have := takes (𝔷.zetaAlphabet false S) a inj le v ⟨_, ok⟩
  cases d <;> rw [sy c _ ok.le t]
  exacts [this ((𝔷.𝔬 j).central sq), this ((𝔷.𝔬 j).central_dual sq)]

theorem of_times [PComplete p B] [PComplete p R] [IsLocalHom σ] (inj : Function.Injective φ) (fr : ∀ a, ∃ x c, c ≠ 0 ∧ φ c * a = φ x) {C : Cut n} {u : 𝔷.Units n S}
    (g : C.𝕋₃ (OO W) D.K →+* B) (loc : IsLocalHom g) {a a' c : (𝔷.zetaAlphabet false S).L → K} (H : ZetaOperatorFamily.Times u (φ.comp g) a a' c) {κ} (ok : ∀ U g k, 𝔷.Ok false S (κ, ⟨T, U, g, k⟩))
    {Θ Θ₁ Θ₂ : Sys D.K R} (h : ∀ l o, Takes σ φ (c ⟨(κ, l), o⟩) (l.of Θ)) (h₁ : ∀ l o, Takes σ φ (a ⟨(κ, l), o⟩) (l.of Θ₁)) (h₂ : ∀ l o, Takes σ φ (a' ⟨(κ, l), o⟩) (l.of Θ₂)) :
    ∃ (f : OO (𝔱.fr n S).Λ →+* R) (_ : IsLocalHom f), (∀ z, f z = σ (g (C.in₀ _ _ ((𝔱.fr n S).ι z)))) ∧ Θ T = glob (wildLev D.K) T (measureRingMap f (u κ).1) * Θ₁ T * Θ₂ T := by
  obtain ⟨B₀, _, _, g₀, φ₀, f, _, su, -, e, hf, H⟩ := H
  obtain ⟨ρ, rfl⟩ := LValueAlgebra.factor su (g := g) fun r m => (map_eq_zero_iff φ inj).1 ((RingHom.congr_fun e r).symm.trans ((congrArg φ₀ m).trans φ₀.map_zero))
  obtain rfl : φ₀ = φ.comp ρ := (RingHom.cancel_right su).1 e
  have : IsLocalHom ρ := ⟨su.forall.2 fun a u => (loc.1 a u).map g₀⟩
  obtain ⟨m, x, x', μ, μ', m₁, m₂, m₀⟩ := H κ T
  refine ⟨σ.comp (ρ.comp f), inferInstance, fun z => congrArg (fun b => σ (ρ b)) (hf z), ?_⟩
  rw [← MC.CoreGluing.MemberSystems.measureRingMap_measureRingMap, ← MC.CoreGluing.MemberSystems.measureRingMap_measureRingMap, ← MC.CoreGluing.MemberSystems.amap_glob_comm, ← MC.CoreGluing.MemberSystems.amap_glob_comm]
  refine special p inj fr (x := x) (x' := x') (μ := fun i => measureRingMap ρ (μ i)) (μ' := fun i => measureRingMap ρ (μ' i)) ?_ ?_ ?_ <;> intro U g k <;> simp only [← map_mul (measureRingMap ρ), FaceLemmas.MeasureRelations.coeff_measureMap_apply]
  · have := h₁ _ (ok U g k); rwa [m₁] at this
  · have := h₂ _ (ok U g k); rwa [m₂] at this
  · have := h _ (ok U g k); rwa [m₀] at this

end ArtinAllFields.EF.MC.MainConjecturePropagation.EdgeProductFormula
