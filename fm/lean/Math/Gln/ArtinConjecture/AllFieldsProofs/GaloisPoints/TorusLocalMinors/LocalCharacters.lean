import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.GaloisPoints.Restriction
import Gln.ArtinConjecture.AllFields.GaloisPoints.ConeDefs
import Gln.ArtinConjecture.AllFields.Monodromy.FiniteGeneration
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.TorusLocalMinors.Jets
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.YTorus2
open ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.Gal Polynomial
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}

theorem loc_place (v : F.Prime) (g : v.D) :
    S.loc v.place g = S.incl v (toCl v.D Set.univ g) := by
  have hm : F.mover v.place ∈ v.D := by
    refine ⟨?_, F.mover_mem _⟩
    show F.mover v.place • v.place = v.place
    rw [F.mover_smul, F.prime_place]
  unfold Fld.Lev.loc
  rw [F.prime_place]
  have hx : F.mover v.place * (g : 𝔾 p) * (F.mover v.place)⁻¹ ∈ v.D := mul_mem (mul_mem hm g.2) (inv_mem hm)
  unfold cl
  rw [dif_pos hx]
  congr 1
  rw [show (⟨_, hx⟩ : v.D) = ⟨_, hm⟩ * g * ⟨_, hm⟩⁻¹ from rfl, map_mul, map_mul, map_inv, mul_inv_cancel_comm]

theorem inclusion_mem (v : F.Prime) (g : v.D) : Subgroup.inclusion (inf_le_right : v.D ≤ F.G) g ∈ Dec v := g.2.1

theorem loc_locRep (a : S.H) (v : S.primes) : S.loc v.1.place (locRep S a v) = S.incl v.1 (S.proj v a) := by
  rw [locRep, Subgroup.coe_inclusion, loc_place, Function.surjInv_eq (toCl_surjective v.1.D Set.univ)]

section
variable {A B : Type} [CommRing A] [IsCNL A] [CommRing B] [IsCNL B] {P : GPt F n A}

theorem map_maximal_le {j : A →+* B} (hj : j.Finite) : (maximalIdeal A).map j ≤ maximalIdeal B := by
  algebraize [j]
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  have hm := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A) (maximalIdeal B)
  exact Ideal.map_le_iff_le_comap.2 (IsLocalRing.eq_maximalIdeal hm).ge

theorem chr_eq_eval (h : IsLocPt b S P) {v : F.Prime} (hvS : v ∈ S.primes) (hv : Deep v) {j : A →+* B} (hj : j.Finite)
    {δ : S.Tor (n + 1) →* Bˣ} (hc : (P.map j).HasChars b S δ) (hs : ∀ a, (δ a).1 - 1 ∈ maximalIdeal B)
    {u : F.G → A[X]} (hu : IsEigen b v (P.mat (frob v)).charpoly (P.η v) u) (i : Fin (n + 1)) {g : F.G} (hg : g ∈ Dec v) :
    (δ (S.emb i (S.loc v.place g))).1 = (u g).eval₂ j (δ (S.emb i (S.loc v.place (frob v)))).1 := by
  set c := (P.mat (frob v)).charpoly with hcdef
  set r : B := (δ (S.emb i (S.loc v.place (frob v)))).1 with hr
  let ev : A[X] →+* B := eval₂RingHom j r
  have hcm : c.Monic := Matrix.charpoly_monic _
  have hc0 : ev c = 0 := by
    show c.eval₂ j r = 0
    rw [← eval_map, hcdef, ← Matrix.charpoly_map, ← GPt.mat_map, hc.roots v hvS hv, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hr])
  have dvd0 : ∀ {a a' : A[X]}, c ∣ a - a' → ev a = ev a' := fun {a a'} ha => by
    obtain ⟨q, hq⟩ := ha
    have := congrArg ev hq
    rwa [map_sub, map_mul, hc0, zero_mul, sub_eq_zero] at this
  have hmod : ∀ a : A[X], ev (a %ₘ c) = ev a := fun a => dvd0 (by
    refine ⟨-(a /ₘ c), ?_⟩
    linear_combination Polynomial.modByMonic_add_div a c)
  let incG : v.D →* F.G := Subgroup.inclusion inf_le_right
  let φ : v.D := ⟨frob v, frob_mem v, (frob v).2⟩
  let τ : v.D := ⟨tau v, tau_mem hv.not_wild, (tau v).2⟩
  have ev1 : ev (u 1) = 1 := by
    have e1 := dvd0 (hu.mul _ (frob_mem v) 1 (one_mem _))
    rw [mul_one, map_mul, show ev (u (frob v)) = r by rw [dvd0 hu.frob]; exact eval₂_X ..] at e1
    exact ((Units.isUnit (δ (S.emb i (S.loc v.place (frob v))))).mul_left_cancel (e1.symm.trans (mul_one r).symm) :)
  let f1 : v.D →* B :=
    { toFun := fun g => ev (u (incG g))
      map_one' := ev1
      map_mul' := fun g g' => by
        rw [map_mul incG, dvd0 (hu.mul _ (inclusion_mem v g) _ (inclusion_mem v g')), map_mul] }
  let ψ : v.D →ₜ* S.Tor (n + 1) :=
    ContinuousMonoidHom.comp ⟨MonoidHom.mulSingle (fun _ : Fin (n + 1) => S.H) i, continuous_mulSingle (A := fun _ : Fin (n + 1) => S.H) i⟩
      ((S.incl v).comp (toCl v.D Set.univ))
  let f2 : v.D →* B := (Units.coeHom B).comp (δ.comp ψ.toMonoidHom)
  have hf2 : ∀ g : v.D, f2 g = (δ (S.emb i (S.loc v.place g))).1 := fun g => by rw [loc_place]; rfl
  have key : ∀ k : ℕ, ∀ x : v.D, Ideal.Quotient.mk (maximalIdeal B ^ k) (f1 x) = Ideal.Quotient.mk _ (f2 x) := by
    intro k
    let q : B →* B ⧸ maximalIdeal B ^ k := (Ideal.Quotient.mk (maximalIdeal B ^ k) : B →+* _).toMonoidHom
    let Q : Subgroup v.D := (q.comp f1).eqLocus (q.comp f2)
    have hQ : IsOpen (Q : Set v.D) := by
      have n2 : ∀ᶠ x in nhds (1 : v.D), q (f2 x) = 1 := by
        have hp : (p : B) ∈ maximalIdeal B := by
          rw [← map_natCast j]; exact map_maximal_le hj (Ideal.mem_map_of_mem j h.p_mem)
        obtain ⟨U, hU⟩ := Iwasawa.AdicCont.of_sub_one_mem (G := S.Tor (n + 1)) (J := maximalIdeal B) (χ := δ) hp hs k
        have : ∀ᶠ y in nhds (1 : S.Tor (n + 1)), y ∈ U := U.isOpen.mem_nhds U.one_mem
        filter_upwards [(ψ.continuous.tendsto' 1 1 (map_one ψ)).eventually this] with x hx
        show Ideal.Quotient.mk _ _ = 1
        rw [← map_one (Ideal.Quotient.mk (maximalIdeal B ^ k)), Ideal.Quotient.eq]
        exact hU _ hx
      have n1 : ∀ᶠ x in nhds (1 : v.D), q (f1 x) = q (f1 1) := by
        algebraize [j]
        have cf : Continuous fun x : v.D => (⟨incG x, inclusion_mem v x⟩ : Dec v) :=
          (continuous_inclusion inf_le_right).subtype_mk _
        obtain ⟨N, -, -, c'⟩ := ((hu.cont.comp cf).map (Polynomial.aeval (R := A) r).toLinearMap)
        filter_upwards [c' k 1] with x hx
        show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
        rw [Ideal.Quotient.eq]
        show ev (u (incG x)) - ev (u (incG 1)) ∈ _
        rw [← hmod, ← hmod (u (incG 1))]
        rw [ringJacobson_eq_maximalIdeal] at hx
        refine Submodule.smul_induction_on hx (fun a ha y _ => ?_) fun a a' ha ha' => add_mem ha ha'
        rw [Algebra.smul_def]
        refine Ideal.mul_mem_right _ _ ?_
        have := Ideal.mem_map_of_mem j ha
        rw [Ideal.map_pow] at this
        exact Ideal.pow_right_mono (map_maximal_le hj) k this
      refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
      filter_upwards [n1, n2] with x h1 h2
      show q (f1 x) = q (f2 x)
      rw [h1, h2, map_one f1, map_one q]
    have hD : IsClosed (v.D : Set (𝔾 p)) := (Place.isClosed_D _).inter F.K.isClosed
    have hH : IsClosed ((Q.map v.D.subtype : Subgroup (𝔾 p)) : Set (𝔾 p)) := by
      rw [Subgroup.coe_map]
      exact hD.isClosedEmbedding_subtypeVal.isClosedMap _ (Q.isClosed_of_isOpen hQ)
    have hτQ : τ ∈ Q := by
      show q (f1 τ) = q (f2 τ)
      congr 1
      rw [hf2 τ]
      show ev (u (tau v)) = _
      have ct := hc.chart v hvS hv i
      rw [dvd0 hu.tau]
      show _ = (δ (S.emb i (S.loc v.place (tau v)))).1
      rw [ct]
      show (chartPolynomial (P.η v) (X ^ b.deg v)).eval₂ j r = _
      simp [chartPolynomial, eval₂_finsetSum, eval₂_pow, hr]
    have hφQ : φ ∈ Q := by
      show q (f1 φ) = q (f2 φ)
      congr 1
      rw [hf2 φ]
      show ev (u (frob v)) = _
      rw [dvd0 hu.frob]
      exact eval₂_X ..
    intro x
    have M := Deep.marked hv
    have := M.isFrob.D_le hH (Place.IsTau.I_le M.moving M.isTau hH ⟨τ, hτQ, rfl⟩) ⟨φ, hφQ, rfl⟩ x.2
    obtain ⟨y, hy, e⟩ := this
    obtain rfl : y = x := Subtype.ext e
    exact hy
  let g' : v.D := ⟨g, hg, g.2⟩
  have : f1 g' = f2 g' := by
    refine sub_eq_zero.1 (IsHausdorff.haus (I := maximalIdeal B) inferInstance _ fun k => ?_)
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    exact Ideal.Quotient.eq.1 (key k g')
  rw [hf2 g'] at this
  exact this.symm

end
end ArtinAllFieldsProofs.YTorus2
