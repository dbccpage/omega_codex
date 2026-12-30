import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.TopDegree
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.BaseCase
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Stalk
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Middle
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Katz
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Lowering
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation
open CategoryTheory IsLocalRing Sh _root_.ArtinAllFields.Cx
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {W A C : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (𝒪 : OrdTh E W) [CommRing A] [ArtinSoluble.CA.IsCNL A] [CommRing C] [ArtinSoluble.CA.IsCNL C] [Algebra A C] {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  [∀ j, Algebra W (R j)] {x : StageRingProduct R →+* A}
variable {D 𝒪} {y : Datum (n + 1) (StageRingProduct R) S} {δ : ArtinAllFields.Pt (OO W) (S.Tor (n + 1)) A} {𝒯 : Set (D.Ops (n + 1) S R × C)} {𝔭 𝔯 : Ideal C} {L : Type} [Field L]

theorem AtSeed.descend [Module.Flat A C] (h : AtSeed C x y δ) (hk : HeckeLike D δ 𝒯) (k : KatzLike D 𝒪 x δ 𝒯) [𝔭.IsPrime] (h0 : (p : C) ∉ 𝔭)
    (on : 𝒪.Th.sheet (δ.map (algebraMap A C)) ≤ 𝔭) (l : Leads 𝔯 n δ 𝔭) (o : OccursModPrime (D.patchedOperatorEnd x ⊥ · y) (top (n + 1) D.K) 𝒯 𝔭) :
    ∃ e, ∀ T t s, (T, t) ∈ 𝒯 → HasValue D s n e y T → t - algebraMap A C (x s) ∈ 𝔯 := by
  induction n generalizing 𝔭 with
  | zero => exact ⟨[], fun T t s m v => l (h.one 𝒪 hk h0 o m v)⟩
  | succ n ih =>
    obtain ⟨int, 𝔦, le, q, i0, edge, l⟩ := l
    obtain ⟨b, o⟩ := h.exists_occ_onFace_of_occ k le i0 (on.trans le) int edge o
    obtain ⟨e, he⟩ := ih h.init (hk.lower h b) ((k.lower h b).mono subset_span) i0 (h.on_init (on.trans le) (edge.ge ⟨false, rfl⟩)) l (h.occursModPrime_lower 𝒪 hk i0 o).span
    exact ⟨b :: e, fun T t s m ⟨T', lo, v⟩ => he T' t s (subset_span ⟨T, m, lo⟩) v⟩

theorem AtSeed.value [FFinite p A] (h : AtSeed C x y δ) [CharZero L] {g : C →+* L} (on : 𝒪.Th.sheet (δ.map (algebraMap A C)) ≤ RingHom.ker g)
    (one : Module.finrank L (line D 𝒪 x y δ g) = 1) (l : Leads 𝔯 n δ (RingHom.ker g)) :
    ∃ e, ∀ T t s, (T, t) ∈ pairs D 𝒪 x y δ g → HasValue D s n e y T → t - algebraMap A C (x s) ∈ 𝔯 := by
  obtain ⟨B, _, _, _, u, k, st, _, -, e⟩ := CyclicPatchedModules.Sd.exists_stalk p (algebraMap A C)
  let := u.toAlgebra
  have : Module.Flat A B := st.flat
  replace e : algebraMap A C = k.comp (algebraMap A B) := e
  have := RingHom.ker_isPrime g
  obtain ⟨sh, he⟩ := h.sheet_comap (𝒪 := 𝒪) e
  have on' := sh.trans (Ideal.comap_mono on)
  obtain ⟨𝒯, a, b, o, ex⟩ := (h.comap e).exists_pairs (g := g.comp k) (φ := g.comp (algebraMap A C)) (P := fun v => (𝒪.Th.hecke (δ.map (algebraMap A C)) v).map g)
    (𝔭 := (RingHom.ker g).comap k) rfl on' (l.comap e).interior (by rw [e]; rfl)
    (fun v m => Polynomial.ext fun i => by simpa [sub_eq_zero] using on (he v m i)) rfl one
  refine ((h.comap e).descend a b (by simp [(Fact.out : p.Prime).ne_zero]) on' (l.comap e) o).imp fun _ H T t s m v => ?_
  obtain ⟨t', m, q⟩ := ex T _ m
  have le {n δ 𝔭} (l : Leads (W := W) (S := S) (A := A) 𝔯 n δ 𝔭) : 𝔭 ≤ 𝔯 := by
    induction n generalizing 𝔭 with
    | zero => exact l
    | succ n ih => exact l.2.elim fun _ k => k.1.trans (ih k.2.2.2.2)
  simpa [e] using sub_mem (Ideal.mem_comap.1 (H T t' s m v)) (le l ((RingHom.sub_mem_ker_iff g).2 q))

end ArtinAllFields.EF.MC.MainConjecturePropagation
