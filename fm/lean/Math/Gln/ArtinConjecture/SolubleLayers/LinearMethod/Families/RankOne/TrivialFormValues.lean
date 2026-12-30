import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Galois.RankOneDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.CriticalPoints
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.TypesAndFrames
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Scalars.Sharpness
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.AlgebraicSequences
namespace ArtinSoluble.L.Fam
open Filter
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {K : LimitField p} [B.Over K.toSubgroup] {S : Set (Place p)}
  [Fact (IsLevel K.toSubgroup S)] {𝒞 𝒞' : Coef p} {ν : Ch K} {V : Values B .one} {π : ℕ → Z.Form}

namespace OneVal
open ArtinSoluble.C.Mix (IsAlgSeq fixedGrp)

open Classical in
theorem halve {G : Subgroup GQ} [Fintype (GQ ⧸ G)] (A : Set GQ) (x : GQ) (hA : ∀ g, ∀ a ∈ G, g * a ∈ A ↔ g ∈ A) (hx : ∀ g, x * g ∈ A ↔ g ∉ A)
    (f : GQ → ℂ_[p]) (hf : ∀ g, ∀ a ∈ G, f (g * a) = f g) (c : ℂ_[p]) (hc : ∀ g ∈ A, f g * f (x * g) = c) :
    ∏ σ : GQ ⧸ G, f σ.out = ∏ σ : GQ ⧸ G, if σ.out ∈ A then c else 1 := by
  rw [← Finset.prod_filter_mul_prod_filter_not _ fun σ : GQ ⧸ G => σ.out ∈ A, Finset.prod_filter, Finset.prod_filter, mul_comm,
    ← Equiv.prod_comp (MulAction.toPerm x), mul_comm, ← Finset.prod_mul_distrib]
  refine Fintype.prod_congr _ _ fun σ => ?_
  obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul G (x • σ.out)
  rw [MulAction.Quotient.mk_smul_out] at e
  by_cases m : σ.out ∈ A <;> simp [e, hA _ _ a.2, hf _ _ a.2, hx, m, hc]

theorem lval (hV : V.IsStd) {t} {α : Z.Form} (le : α.G ≤ CharacterCase.biquadraticSubgroup B) (w : ∀ g, α.wt g = {(CharacterCase.half B t).indicator 1 g}) (S) :
    NormalizedLValue B (V.per t) α S = α.Val B.ι (CharacterCase.half B t) (CharacterCase.halfSystemType B t).Ω S ∅ := by
  classical
  have := α.G.quotient_finite_of_isOpen (Z.PadicHeckeCharacter.open_grp (K := α.K))
  have := Fintype.ofFinite (GQ ⧸ α.G)
  obtain ⟨c, hc⟩ := hV.per t
  have inv : ∀ g, ∀ a ∈ α.G, g * a ∈ CharacterCase.half B t ↔ g ∈ CharacterCase.half B t := fun g a m => (CharacterCase.good B t).mul_mem g a (le m)
  have cj : ∀ g, Qb.conj * g ∈ CharacterCase.half B t ↔ g ∉ CharacterCase.half B t := (CharacterCase.good B t).conj_mem
  obtain ⟨x, xE, xr⟩ : ∃ x ∉ B.E, x B.root = B.root := by
    obtain ⟨s, n⟩ : ∃ s, B.dec 1 s ∉ B.E₀ := (BaseAux.exists_moves (c := -B.d₀) (r := B.j B.root) (by simp [← map_pow, B.root_sq])
      (by simpa using B.inert)).imp fun s h => by rwa [B.dec_one, B.dec₀_mem_E₀]
    have m : toAbsoluteGalois p (B.dec 1 s) ∈ B.E := B.auxElement_mem_limitFieldOfE
    exact ⟨Qb.conj * _, fun h => B.imaginary ((mul_mem_cancel_right m).1 h),
      Iff.mpr (((CharacterCase.good B true).conj_mem _).2 fun h => n (B.mem_E₀.2 (Iff.mpr h rfl))) rfl⟩
  have same : ∀ g, x * g ∈ CharacterCase.half B t ↔ g ∈ CharacterCase.half B t := fun g => iff_congr (x.injective.eq_iff' xr) .rfl
  have e := (halve _ _ inv cj (fun g => if g ∈ CharacterCase.half B t then V.per t 1 * (CharacterCase.halfSystemType B t).Ω g else V.per t 0)
    (fun g a m => by simp only [inv g a m, (CharacterCase.good B t).Ω_mul g a (le m)]) (c : ℤ) fun g m => by simp [cj, m, ← hc g m, mul_right_comm]).trans
    (halve (G := α.G) B.E x (fun g a m => B.E.toSubgroup.mul_mem_cancel_right (le m).1)
      (fun g => (Subgroup.mul_mem_iff_of_index_two B.index).trans (iff_false_left xE)) (fun g => if g ∈ CharacterCase.half B t then ((c : ℤ) : ℂ_[p]) else 1)
      (fun g a m => by simp only [inv g a m]) 1 fun g _ => by by_cases m : g ∈ CharacterCase.half B t <;> simp [same, m, ← Int.cast_mul])
  rw [NormalizedLValue, Z.Form.Val, Z.Form.Per, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  refine congrArg (· * _) (eq_of_div_eq_one (.trans ?_ (e.trans (by simp))))
  rw [← Finset.prod_div_distrib]
  exact Fintype.prod_congr _ _ fun σ => by by_cases m : σ.out ∈ CharacterCase.half B t <;> simp [w, cj, m]

theorem isLift (fixed : IsFixedField K.toSubgroup) {ψ : Z.Twist K} {k S' Y} (a : IsAlgSeq B.toZ S ψ k S' Y) {χ : Ch K}
    (e : ∀ g, (χ g).1 = P.toPadicComplex₂ (ψ g).1) : IsLift B χ Y k where
  lim s m := e _ ▸ C.Mix.AlgebraicSequences₂.tendsto a s m
  alg G h := (a.alg.and ((C.Mix.MixedFunctionalEquation.fieldSeq fixed).unique h)).mono fun _ k => by rw [k.2]; exact k.1.2
  pow := (C.Mix.AlgebraicSequences₂.pow fixed a).imp fun _ h => ⟨h.1, fun _ _ => h.2.mono fun _ k g _ => e g ▸ k g⟩

theorem cen_eq_one {S₀} (hπ : IsLim B .one K π S₀ 𝒞) (one : ∀ m, (π m).IsPadicAvatar B.ι 1) : cen B K π = 1 := by
  obtain ⟨ω, l, c⟩ := hπ.cen_spec
  refine ContinuousMonoidHom.ext ((Dense.preimage (denseRange_ofSeq p) (f := (Subtype.val : K.toSubgroup → _)) K.isOpen.isOpenMap_subtype_val).induction ?_
    (isClosed_eq (map_continuous _) (map_continuous _)))
  rintro ⟨_, i⟩ ⟨s, rfl⟩
  refine Units.ext (tendsto_nhds_unique_of_eventuallyEq (l.lim s i) (tendsto_const_nhds (x := 1)) ?_)
  filter_upwards [c, (hπ.field s).1 i] with m c i
  refine LimitFieldTwists.cc_unique c ⟨(one m).char, (one m).frob.mono fun v k φ f => ?_⟩ _ i
  simp [k φ f, (one m).rank, Polynomial.coeff_one]

end OneVal

end ArtinSoluble.L.Fam
