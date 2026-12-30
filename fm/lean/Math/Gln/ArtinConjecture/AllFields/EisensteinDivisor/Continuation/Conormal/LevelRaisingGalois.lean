import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.JointDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrix
import Gln.ArtinConjecture.AllFields.GaloisPoints.DemushkinPresentation
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.NodeAlgebra
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n m : ℕ} {b : Frame F} {j : Fin (n + 1)}

theorem exists_unit (hS : S.HasSplitArtinAndInjectiveUnits) {η} (h : η ∈ S.homs ℤ_[p]) : ∃ a : S.U₀, ∀ g, S.kummerClass a g = PadicInt.toZMod (η g) := by
  obtain ⟨a, ha, e⟩ := BaseChange₃.kummerClass_surjective_of_hypU hS (η := fun g => PadicInt.toZMod (η g)) ⟨by simp [h.1], fun g hg => by simp [h.2 g hg]⟩
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 h
  exact ⟨⟨a, ha, fun g hg => by simp [e, hf, (f.isOfFinOrder hg).eq_one']⟩, congrFun e⟩

theorem exists_dual (hS : S.Full) {v : S.primes} (wild : Wild v.1) (B : LocBasis v.1) (k) :
    ∃ a : S.U₀, ∀ l, S.kummerClass a (B.g l) = if k = l then 1 else 0 := by
  let ι : v.1.D →* Dec v.1 := .mk' (fun g => ⟨⟨g, g.2.2⟩, g.2.1⟩) fun _ _ => rfl
  let f : v.1.H →* Multiplicative ℤ_[p] := QuotientGroup.lift (clKer v.1.D Set.univ) ((B.l k).toMonoidHom.comp ι) fun g hg =>
    (B.tors (ι g)).1 ⟨(ι g).2, by
      rw [show cl v.1.D Set.univ (ι g).1 = 1 from (cl_coe g).trans ((QuotientGroup.eq_one_iff g).2 hg)]; exact .one⟩ k
  obtain ⟨η, hη, e⟩ := BaseChange₃.exists_hom (V := {w | w ∈ S ∧ w.IsDeep F.G}) (fun g hg w h => ⟨(S.smul_mem_iff hg).2 h.1, h.2.smul hg⟩)
    (fun _ h => h) (fun η hη h => hS.l1 η hη fun w a b => h w ⟨a, b⟩) (f.comp (S.proj v).toMonoidHom)
  obtain ⟨a, ha⟩ := exists_unit (BaseChange₃.hypU_of_full hS) hη
  refine ⟨a, fun l => ?_⟩
  have : f (S.proj v (S.loc v.1.place (B.g l).1)) = B.l k (B.g l) := by
    rw [S.loc_place, S.proj_incl, cl_of_mem (K := v.1.D) (g := (B.g l).1) ⟨(B.g l).2, (B.g l).1.2⟩]; rfl
  rw [ha, (e _ (S.mem_primes.1 v.2) (fun h => Deep.not_wild h.2 wild) _ (B.g l).2).trans (congrArg Multiplicative.toAdd this), B.dual]
  simp

section
open Matrix
variable {A R ι : Type} [CommRing A] [IsCNL A] [CommRing R] [Algebra A R] [Fintype ι] [DecidableEq ι] {ρ : MatRep F.G ι R}
  {b c : F.G → ι → R} {s s' : F.Prime → ι → R} {e e' : F.G → R} {side : Bool}

theorem arrow_down (h : S.DeepLE T) (unr : ∀ g ∈ inertiaOff F.G S.set, ρ g = 1)
    (reg : ∀ v ∈ T.primes \ S.primes, ∃ φ ∈ Dec v, IsUnit (ρ φ - 1)) (hb : IsArrow A T ρ b s side) : IsArrow A S ρ b s side := by
  refine ⟨⟨hb.mem.1, hb.mem.2, fun g ⟨w, hw, hg⟩ => ?_⟩, fun v hv => hb.split v (primes_subset.2 h.le hv)⟩
  by_cases hT : w ∈ T
  swap
  · exact hb.mem.3 g ⟨w, hT, hg⟩
  obtain ⟨φ, hφ, u⟩ : ∃ φ : F.G, ↑φ ∈ w.D ⊓ F.G ∧ IsUnit (ρ φ - 1) := by
    obtain ⟨φ, hφ, u⟩ := reg (F.prime w) (by simpa using ⟨hT, hw⟩)
    let k : F.G := ⟨_, F.mover_mem w⟩
    refine ⟨k⁻¹ * φ * k, Fld.Lev.mover_conj_mem.1 ?_, ?_⟩
    · rw [show F.mover w * ↑(k⁻¹ * φ * k) * (F.mover w)⁻¹ = φ by simp [k, mul_assoc]]; exact ⟨hφ, φ.2⟩
    · simpa only [mul_sub, sub_mul, mul_one, ← map_mul, inv_mul_cancel, map_one] using
        (((Group.isUnit k⁻¹).map ρ).mul u).mul ((Group.isUnit k).map ρ)
  have := congrArg b (show φ * g = g * φ from Subtype.ext ((h.deep w hT hw).commute hφ ⟨w.I_le_D hg, g.2⟩))
  rw [Mx.col_mul hb, Mx.col_mul hb, unr g ⟨w, hw, hg⟩, one_mulVec, add_comm, add_left_inj] at this
  exact mulVec_injective_of_isUnit u (by simp [sub_mulVec, this])

theorem triple_down (hp : (p : A) ∈ nonunits A) (le : S ≤ T) (hb : IsArrow A T ρ b s false) (hc : IsArrow A T ρ.dual c s' true)
    (hb' : IsArrow A S ρ b s false) (hc' : IsArrow A S ρ.dual c s' true) (he : IsCorner A T b c e) (he' : IsCorner A S b c e')
    {a : T.H} (ha : a ∈ T.U) (new : ∀ v : T.primes, v.1.place ∉ S → ∃ τ ∈ v.1.place.I, T.part {v} a = T.loc v.1.place τ) :
    triple T b c s s' e a = triple S b c s s' e' (T.mapH S le_rfl a) := by
  have he'' : IsCorner A T b c e' := ⟨he'.1, he'.2, fun g ⟨w, hw, hg⟩ => he'.3 g ⟨w, fun h => hw (le h), hg⟩⟩
  have := Mx.sum_global hp (f := fun g => e g - e' g) (fun g h => by rw [he.1, he'.1]; ring) (he.2.sub he'.2)
    (fun g hg => by rw [he.3 g hg, he''.3 g hg, sub_zero]) ha
  refine (show _ = triple T b c s s' e' a by
    simp only [triple, thetaAt, Finset.sum_sub_distrib] at this ⊢; linear_combination this).trans (.symm ?_)
  refine Fintype.sum_of_injective (fun v => ⟨v.1, primes_subset.2 le v.2⟩) (fun _ _ h => Subtype.ext (Subtype.mk.inj h)) _ _ (fun v hv => ?_) fun v => ?_
  · have hS : v.1.place ∉ S := fun h => hv ⟨⟨v, S.mem_primes.2 h⟩, rfl⟩
    obtain ⟨χ, hχ⟩ := Mx.exists_desc hp Set.univ (f := fun g : v.1.D => thetaAt b c s s' e' v (Subgroup.inclusion inf_le_right g))
      (fun g h => by rw [map_mul]; exact Mx.theta_mul hb hc he'' v.2 g.2.1 h.2.1)
      ((Mx.theta_cont hb hc he'' v).comp (continuous_inclusion (inf_le_right : v.1.D ≤ F.G))) fun _ ⟨_, h, _⟩ => (h trivial).elim
    obtain ⟨τ, hτ, E⟩ := new v hS
    replace E := congrArg (T.proj v) E
    rw [T.proj_part, if_pos (Set.mem_singleton v), T.loc_place, T.proj_incl] at E
    rw [locRep, hχ, Function.surjInv_eq (toCl_surjective _ _), E]
    by_cases m : τ ∈ v.1.D
    · have off : Subgroup.inclusion inf_le_right (⟨τ, m⟩ : v.1.D) ∈ inertiaOff F.G S.set := ⟨_, hS, hτ⟩
      rw [cl_of_mem m, ← hχ, thetaAt, he'.3 _ off, hb'.mem.3 _ off, hc'.mem.3 _ (Mx.inv_off off)]
      simp
    · rw [cl, dif_neg m, map_one]; rfl
  · have : S.proj v (T.mapH S le_rfl a) = T.proj ⟨v.1, primes_subset.2 le v.2⟩ a :=
      T.eq_of_loc ((S.proj v).comp (T.mapH S le_rfl)) (T.proj ⟨v.1, primes_subset.2 le v.2⟩)
        (fun w hw g hg => congrArg (S.proj v) (T.levelNormHom_loc S le_rfl hw hg.2)) a
    simp only [locRep, this]

end

end ArtinAllFields.EisensteinContinuation₃.NodeAlgebra
