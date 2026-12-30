import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Pencil.DividedDifferences
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
open ArtinSoluble Gal EisensteinContinuation₃.SelmerMatrixPencil
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {k : Type} [CommRing k]

variable (S) in
def Tame (x : F.G → k) : Prop := x ∈ S.homs k ∧ ∀ v, Wild v → ∀ g ∈ Dec v, x g = 0

variable (hS : S.Full) (dp : S.IsDeep)
include hS dp

theorem Tame.lift {x : F.G → ZMod p} (h : Tame S x) : ∃ η : F.G → ℤ_[p], Tame S η ∧ ∀ g, PadicInt.toZMod (η g) = x g := by
  classical
  obtain ⟨η, m, e⟩ : ∃ η ∈ S.homs ℤ_[p], ∀ g, PadicInt.toZMod (η g) = x g := by
    obtain ⟨n, η, γ, hη, H⟩ := EisensteinContinuation₃.SelmerMatrixPencil.exists_basis S
    refine ⟨∑ i, ((x (γ i)).val : ℤ_[p]) • η i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hη i), fun g => ?_⟩
    rw [H _ (ZMod.natCast_self p) _ h.1 (torsion_of_wild hS dp h.1 h.2) g]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, map_natCast, ZMod.natCast_zmod_val]
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 m
  have ex (v : S.primes) (a : v.1.H) : (p : ℤ_[p]) ∣ if Wild v.1 then (f (S.art (S.incl v a))).toAdd else 0 := by
    split_ifs with w
    swap; simp
    obtain ⟨g, hg, rfl⟩ : ∃ g ∈ v.1.place.D ⊓ F.G, cl _ _ g = a := QuotientGroup.induction_on a fun g => ⟨g.1, g.2, cl_of_mem g.2⟩
    rw [← S.loc_place, S.artin_loc (S.mem_primes.1 v.2) ⟨g, hg.2⟩ hg.1, ← hf, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
    exact (e _).trans (h.2 _ w _ hg.1)
  choose c hc using ex
  have add (v a b) : c v (a * b) = c v a + c v b := mul_left_cancel₀ (NeZero.ne (p : ℤ_[p])) (by simp only [mul_add, ← hc]; split_ifs <;> simp)
  obtain ⟨ξ, m', hξ⟩ := BaseChange₃.exists_hom (S := S) (V := S.set \ pPlaces p) (fun g hg w h => ⟨S.isLevel.stable g hg w h.1, mt Place.smul_mem_pPlaces.1 h.2⟩)
    (fun w h => ⟨h.1, (dp w h.1).resolve_left h.2⟩) (fun η m h => hS.l1 η m fun w m d => h w ⟨m, d.1.not_mem_pPlaces⟩)
    (.mk' (fun a => .ofAdd (∑ v, c v (a v))) fun a b => (Finset.sum_congr rfl fun v _ => add v (a v) (b v)).trans Finset.sum_add_distrib)
  refine ⟨η - (p : ℤ_[p]) • ξ, ⟨sub_mem m (Submodule.smul_mem _ _ m'), fun v w g hg => sub_eq_zero.2 ?_⟩, by simp [e]⟩
  have mem : v.place ∈ S := S.isLevel.2 w
  rw [Pi.smul_apply, hξ _ mem (fun h => h.2 w) g hg, hf, ← S.artin_loc mem g hg, S.loc_place]
  suffices ∀ a, (f (S.art (S.incl v a))).toAdd = p * ∑ u, c u (S.incl v a u) from this _
  intro a
  rw [Fintype.sum_eq_single (⟨v, S.mem_primes.2 mem⟩ : S.primes), ← hc, if_pos w,
    show S.incl v a ⟨v, S.mem_primes.2 mem⟩ = a from Pi.mulSingle_eq_same (M := fun v : F.Prime => v.H) v a]
  intro u n
  rw [show S.incl v a u = 1 from Pi.mulSingle_eq_of_ne (M := fun v : F.Prime => v.H) (fun e : u.1 = v => n (Subtype.ext e)) a]
  simpa using add u 1 1

theorem Tame.span [CharP k p] {x : F.G → k} (h : Tame S x) (s : ℤ_[p] →+* k) {V : Submodule k (F.G → k)} (H : ∀ η, Tame S η → s ∘ η ∈ V) : x ∈ V := by
  classical
  let := ZMod.algebra k p
  obtain ⟨n, η, γ, -, e⟩ := EisensteinContinuation₃.SelmerMatrixPencil.exists_basis S
  have b := Module.Free.chooseBasis (ZMod p) k
  choose ξ t hξ using fun j => Tame.lift hS dp (x := fun g => b.repr (x g) j) ⟨⟨by simp [h.1.1], fun g m => by simp [h.1.2 g m]⟩, fun v w g m => by simp [h.2 v w g m]⟩
  convert V.sum_mem (t := Finset.univ.biUnion fun i => (b.repr (x (γ i))).support) fun j _ => V.smul_mem (b j) (H _ (t j)) using 1
  ext g
  rw [Finset.sum_apply, ← b.linearCombination_repr (x g), Finsupp.linearCombination_apply]
  refine (Finsupp.sum_of_support_subset _ (fun j => not_imp_not.1 fun m => ?_) _ (by simp)).trans (Finset.sum_congr rfl fun j _ => ?_)
  · rw [e k (by simp) x h.1 (torsion_of_wild hS dp h.1 h.2) g]
    simp only [← nsmul_eq_mul', map_sum, map_nsmul]
    simp at m; simp [m]
  · rw [Pi.smul_apply, Function.comp, map_padicInt_eq_toZMod_val (by simp), hξ, smul_eq_mul, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

end ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
