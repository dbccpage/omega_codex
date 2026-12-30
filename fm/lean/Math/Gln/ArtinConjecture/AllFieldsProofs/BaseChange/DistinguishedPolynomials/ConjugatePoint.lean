import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.Monodromy.Conjugation
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Statement
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.DistinguishedPolynomials.Flag
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DistinguishedPolynomialComparison
open ArtinSoluble ArtinAllFields
open Gal ArtinAllFields.Fld.Lev IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R] [IsLocalRing R]
  {n : ℕ} {S : F.Lev} {s : 𝔾 p}

theorem exists_conjPt (C : S.ConjBy S s) {A : Type} [CommRing A] [Algebra A R] {P : GPt F n R} {x : Pt O (S.Tor (n + 1)) R}
    (hS : S.HasSplitArtinAndInjectiveUnits) (hseed : S.IsSeedPt x.centre) (inv : x.pull (torMap (n + 1) C.onH) = x) (fl : IsFlagged S A P) (ab : P.Above x) :
    ∃ Q : GPt F n R, Q.t = P.t ∧ (∀ g, Q.x g = P.x (C.onG g)) ∧ IsFlagged S A Q ∧ Q.Above x := by
  have ht : ∀ j, P.t j ∈ Ring.jacobson R := fun j => by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; exact ab.t_mem j
  let w' (v : F.Prime) : Place p := s • v.place
  let v' (v : F.Prime) : F.Prime := F.prime (w' v)
  let c (v : F.Prime) : F.G := ⟨F.mover (w' v), F.mover_mem _⟩
  have c_smul (v) : (c v : 𝔾 p) • w' v = (v' v).place := F.mover_smul _
  have inT (v : F.Prime) (g : F.G) : ((c v * C.onG g * (c v)⁻¹ : F.G) : 𝔾 p) ∈ (v' v).place.D ↔ (g : 𝔾 p) ∈ v.place.D := by
    rw [← c_smul]
    push_cast
    exact Place.conj_mem_D_smul.trans (by rw [C.coe_onG]; exact Place.conj_mem_D_smul)
  have wild_iff (v) : Wild (v' v) ↔ Wild v := by
    show (v' v).place ∈ pPlaces p ↔ v.place ∈ pPlaces p
    rw [← c_smul]
    exact Place.smul_mem_pPlaces.trans Place.smul_mem_pPlaces
  have up_eq (v) : up (v' v) = up v := by
    have st := (E.isPrimeSet_P le_rfl).stable
    classical
    show decide _ = decide _
    refine decide_eq_decide.2 ?_
    rw [← c_smul]
    exact (st.smul_mem_iff (F.le (c v).2)).trans (st.smul_mem_iff C.mem)
  have ab_eq (v : F.Prime) (g : F.G) (hv : v.place ∈ S) (i : Fin (n + 1)) :
      x.chr (S.emb i (S.loc (v' v).place ↑(c v * C.onG g * (c v)⁻¹))) = x.chr (S.emb i (S.loc v.place g)) := by
    rw [← c_smul]
    push_cast
    rw [S.loc_smul (c v).2, C.coe_onG, ← levelConjugationHom_loc S S (fun a => (C.fld a).2) hv g.2]
    conv_rhs => rw [← inv, Pt.chr_pull]
    refine congrArg x.chr (funext fun l => ?_)
    exact (congrFun (torMap_emb C.onH i _) l).symm
  have b₁ (v) : groupLaw₂ P.t (P.x (c v)⁻¹) (P.x (c v)) = 1 := by rw [← fl.mul, inv_mul_cancel, fl.one]
  have b₂ (v) : groupLaw₂ P.t (P.x (c v)) (P.x (c v)⁻¹) = 1 := by rw [← fl.mul, mul_inv_cancel, fl.one]
  have eX (v : F.Prime) (g : F.G) : groupLaw₂ P.t (groupLaw₂ P.t (P.x (c v)⁻¹) (P.x (c v * C.onG g * (c v)⁻¹))) (P.x (c v)) = P.x (C.onG g) := by
    rw [← fl.mul, ← fl.mul]; congr 1; group
  have main (v : F.Prime) (u : Bool) {K : Mat n R} (hK : IsUni (!u) K) :=
    conj_flag P.t ht (up := u) hK (b₁ v) (b₂ v)
  choose kw kw1 kw2 using fun v => main v (up v) (K := P.k (v' v)) (up_eq v ▸ fl.uni (v' v))
  classical
  refine ⟨⟨P.t, fun g => P.x (C.onG g), fun v => if Wild v then kw v else 1, 0⟩, rfl, fun _ => rfl,
    { one := by show P.x (C.onG 1) = 1; rw [map_one]; exact fl.one
      mul := fun g h => by show P.x (C.onG (g * h)) = _; rw [map_mul]; exact fl.mul _ _
      cont_y := fun i l => (fl.cont_y i l).comp ?_
      cont_e := fun j => (fl.cont_e j).comp ?_
      unr := fun g ⟨w, hw, hg⟩ => fl.unr _ ⟨s • w, mt (C.lev w).1 hw, Place.conj_mem_I_smul.2 hg⟩
      uni := fun v => ?_
      k_tame := fun v h => if_neg h
      tri := fun v h g hg => ?_
      tors := fun v h g hg => ?_ },
    { t_mem := ab.t_mem, span := ?_, wild := fun v h g hg i => ?_, tame := fun v hv h => ?_, diag := fun g i => ?_ }⟩
  · exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  · exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  · show IsUni _ (if Wild v then kw v else 1)
    by_cases h : Wild v
    · rw [if_pos h]; exact kw1 v
    · rw [if_neg h]; exact isUni_one
  · have := (kw2 v (P.x (c v * C.onG g * (c v)⁻¹)) (up_eq v ▸ fl.tri _ ((wild_iff v).2 h) _ ((inT v g).2 hg))).1
    rw [eX] at this
    simpa only [GPt.loc, if_pos h] using this
  · have hg' : c v * C.onG g * (c v)⁻¹ ∈ Tors (v' v) := by
      refine ⟨(inT v g).2 hg.1, ?_⟩
      let a : 𝔾 p := c v * s
      have e : ((c v * C.onG g * (c v)⁻¹ : F.G) : 𝔾 p) = a * g * a⁻¹ := by push_cast [C.coe_onG]; simp only [a]; group
      have ha : ∀ b ∈ v.D, a * b * a⁻¹ ∈ (v' v).D := fun b hb => Subgroup.mem_inf.2
        ⟨by rw [← c_smul, ← mul_smul]; exact Place.conj_mem_D_smul.2 (Subgroup.mem_inf.1 hb).1, by
          have : ((c v * C.onG ⟨b, (Subgroup.mem_inf.1 hb).2⟩ * (c v)⁻¹ : F.G) : 𝔾 p) ∈ F.G := Subtype.prop _
          push_cast [C.coe_onG] at this
          simpa only [a, mul_inv_rev, mul_assoc] using this⟩
      have q := (Cl.conj (S := Set.univ) (T := Set.univ) a ha fun _ _ => trivial).toMonoidHom.isOfFinOrder hg.2
      rw [e]
      convert q using 1
      exact (Cl.conj_cl ha (fun _ _ => trivial) (Subgroup.mem_inf.2 ⟨hg.1, g.2⟩)).symm
    obtain ⟨d, e⟩ := fl.tors _ ((wild_iff v).2 h) _ hg'
    obtain ⟨-, q₁, q₂⟩ := kw2 v (P.x (c v * C.onG g * (c v)⁻¹)) (up_eq v ▸ fl.tri _ ((wild_iff v).2 h) _ hg'.1)
    rw [eX] at q₁ q₂
    refine ⟨fun i => ?_, ?_⟩
    · simp only [GPt.δ, GPt.loc, if_pos h]
      exact (q₁ i).trans (d i)
    · simpa only [GPt.loc, if_pos h] using q₂ d e
  · rw [show Set.range (fun g => (P.x (C.onG g)).y) = Set.range fun g => (P.x g).y from
      (Function.Surjective.range_comp (g := fun g : F.G => (P.x g).y) (f := fun g : F.G => C.onG g) fun a => ⟨C.inv.onG a, C.onG_inv a⟩)]
    exact ab.span
  · obtain ⟨-, q₁, -⟩ := kw2 v (P.x (c v * C.onG g * (c v)⁻¹)) (up_eq v ▸ fl.tri _ ((wild_iff v).2 h) _ ((inT v g).2 hg))
    rw [eX] at q₁
    simp only [GPt.δ, GPt.loc, if_pos h]
    rw [q₁ i, ← ab_eq v g (S.isLevel.pPlaces_subset h) i]
    exact ab.wild _ ((wild_iff v).2 h) _ ((inT v g).2 hg) i
  · have hs : (v' v).place ∈ S := by
      rw [← c_smul, S.smul_mem_iff (c v).2]; exact (C.lev _).2 (S.mem_primes.1 hv)
    obtain ⟨K, hK, hK'⟩ := ab.tame _ (S.mem_primes.2 hs) (mt (wild_iff v).1 h)
    obtain ⟨k, hk, hk'⟩ := main v true hK
    refine ⟨k, hk, fun g hg => ?_⟩
    obtain ⟨a, b⟩ := hK' (c v * C.onG g * (c v)⁻¹) ((inT v g).2 hg)
    obtain ⟨q₀, q₁, -⟩ := hk' _ a
    rw [eX] at q₀ q₁
    exact ⟨q₀, fun i => ((q₁ i).trans (b i)).trans (congrArg Units.val (ab_eq v g (S.mem_primes.1 hv) i))⟩
  · have h0 := ab.diag (C.onG g) i
    have key : ¬ IsUnit ((x.chr (S.glob i (S.toCl (C.onG g))) : R) - x.chr (S.glob i (S.toCl g))) := by
      have hU : (C.onH (S.sec (S.toCl g)))⁻¹ * S.sec (S.toCl (C.onG g)) ∈ S.U := by
        rw [mem_U, map_mul, map_inv, C.art_onH_eq_onCl_art, hS.artin_section, hS.artin_section, ← C.onCl_toCl, inv_mul_cancel]
      have m := (eis_le_iff.1 hseed.eis_le).2 i _ hU
      rw [Ideal.mem_comap, map_sub, map_one, ← Pt.coe_chr] at m
      have el : (x.chr (S.emb i (C.onH (S.sec (S.toCl g)))) : Rˣ) = x.chr (S.emb i (S.sec (S.toCl g))) := by
        conv_rhs => rw [← inv, Pt.chr_pull]
        exact congrArg x.chr (torMap_emb C.onH i _).symm
      show ¬ IsUnit ((x.chr (S.emb i (S.sec (S.toCl (C.onG g)))) : R) - x.chr (S.emb i (S.sec (S.toCl g))))
      rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal]
      rw [map_mul, map_inv, map_mul, map_inv, el] at m
      have := Ideal.mul_mem_left (maximalIdeal R) (x.chr (S.emb i (S.sec (S.toCl g))) : R) m
      rw [mul_sub, mul_one, ← Units.val_mul, mul_inv_cancel_left] at this
      exact this
    intro u
    have h1 := add_mem ((mem_maximalIdeal _).2 h0) ((mem_maximalIdeal _).2 key)
    rw [sub_add_sub_cancel] at h1
    exact (mem_maximalIdeal _).1 h1 u

end ArtinAllFieldsProofs.DistinguishedPolynomialComparison
