import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingInduction.Ultralimits
set_option autoImplicit false
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton Filter IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.UltralimitLink
variable {N : ℕ} {A A' : Type} [CommRing A] [CommRing A']

theorem map_th (f : A →+* A') (u : ℤˣ) (X : GL (Fin N) A) :
    Matrix.GeneralLinearGroup.map f (th u X) = th u (Matrix.GeneralLinearGroup.map f X) := by
  unfold th
  split_ifs
  · rfl
  · ext i j
    simp only [inverseTranspose₆, ← map_inv, Matrix.GeneralLinearGroup.map_apply, Matrix.transpose_apply]

theorem jac_map (f : A →+* A') (hs : Function.Surjective f) {a : A} (h : a ∈ Ring.jacobson A) :
    f a ∈ Ring.jacobson A' := by
  rw [← Ideal.jacobson_bot] at h ⊢
  refine Ideal.mem_jacobson_bot.2 fun y => ?_
  obtain ⟨z, rfl⟩ := hs y
  simpa using (Ideal.mem_jacobson_bot.1 h z).map f

theorem signMatrix_map_eq (f : A →+* A') (u : ℤˣ) : (sg N A u).map f = sg N A' u := by
  rw [sg, sg, Matrix.diagonal_map (map_zero f)]
  congr 1
  funext i
  simp [apply_ite f]

theorem push_lift {δ s : Qb} {F : Fld} {f : A →+* A'} (hs : Function.Surjective f) {ρ : Rep N A}
    (h : ArtinGalois.Lift.IsLift δ s F ρ) : ArtinGalois.Lift.IsLift δ s F (push f ρ) where
  hom a ha b hb := by simp [push, h.hom a ha b hb, map_th]
  cont k := by
    obtain ⟨U, hU, h'⟩ := h.cont k
    refine ⟨U, hU, fun g hg hgH i j => ?_⟩
    have hm := Ideal.mem_map_of_mem f (h' g hg hgH i j)
    rw [Ideal.map_pow] at hm
    have hle : (Ring.jacobson A).map f ≤ Ring.jacobson A' :=
      Ideal.map_le_iff_le_comap.2 fun a ha => jac_map f hs ha
    have := Ideal.pow_right_mono hle k hm
    have e : f (((ρ g).val - 1) i j) = ((push f ρ g).val - 1) i j := by
      simp [push, Matrix.one_apply, apply_ite f]
    exact e ▸ this
  red g hg i j := by
    have := jac_map f hs (h.red g hg i j)
    rw [map_sub, ← Matrix.map_apply (f := f) (M := sg N A _), signMatrix_map_eq] at this
    exact this

theorem push_unr {δ : Qb} {F : Fld} {S : Ideal Zb → Prop} (f : A →+* A') {ρ : Rep N A}
    (h : UnrOff δ F S ρ) : UnrOff δ F S (push f ρ) := fun P hP hS g hg =>
  ⟨by simp [push, (h P hP hS g hg).1], (h P hP hS g hg).2⟩

theorem map_factor {J K : Ideal A} (hJK : J ≤ K) (X : GL (Fin N) A) :
    Matrix.GeneralLinearGroup.map (Ideal.Quotient.factor hJK) (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk J) X)
      = Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk K) X := by
  exact Units.ext (Matrix.ext fun i j => Ideal.Quotient.factor_mk hJK _)

theorem map_mono {J K : Ideal A} (hJK : J ≤ K) {X Y : GL (Fin N) A}
    (h : Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk J) X = Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk J) Y) :
    Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk K) X = Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk K) Y := by
  rw [← map_factor hJK, h, map_factor]

theorem eventually_ultralimitChi_eq_chi (x : Qb) (g : ℕ → G) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ultralimitQuadraticCharacter x g = ArtinGalois.Lift.chi x (g n) := by
  by_cases h : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), g n x = x
  · exact h.mono fun n hn => by simp [ultralimitQuadraticCharacter, ArtinGalois.Lift.chi, h, hn]
  · exact (Ultrafilter.eventually_not.2 h).mono fun n hn => by simp [ultralimitQuadraticCharacter, ArtinGalois.Lift.chi, h, hn]

variable {p : ℕ} [Fact p.Prime]

theorem main (h73 : PropB7_3) (S : NewtonLiftingData p) (x₀ x₁ : S.B.R →ₐ[OE S.E] OE S.E) (r₀ r₁ : Rep p (OE S.E))
    (ι : Type) [Finite ι] (Q : ℕ → FrobeniusTameData ι) (hP : Pts S x₀ x₁ r₀ r₁)
    (hQ : ∀ᶠ n in atTop, (Q n).Ok p n S.F ∧ S.Full (Q n).φ) : ∃ ρ, IsLink S x₀ x₁ r₀ r₁ Q ρ := by
  have hk := hP.ker
  have hjac : Ring.jacobson S.B.R = maximalIdeal S.B.R := IsLocalRing.ringJacobson_eq_maximalIdeal _
  have hpm : (p : S.B.R) ∈ maximalIdeal S.B.R := by
    have := S.B.lam (p : OE S.E) LocalLiftingRing.norm_natCast_coefficientRing_lt_one
    simpa using this
  have ham : S.𝔞 ≤ maximalIdeal S.B.R := a_le hk
  let J : ℕ → Ideal S.B.R := fun n => sat S.𝔞 n ⊔ pa p n S.𝔞
  have hJa : ∀ {n}, 1 ≤ n → J n ≤ S.𝔞 := fun hn => sup_le (sat_le hk hn) Ideal.mul_le_right
  have hev : ∀ᶠ n in atTop, ∃ ρ : Rep p S.B.R, S.IsTameProjectorLift (Q n) (J n) (push (Ideal.Quotient.mk (J n)) ρ) ∧
      Agree (Gal S.F) _ _ (sat S.𝔞 n ⊔ pa p S.m S.𝔞) (push (Ideal.Quotient.mk (J n)) ρ) S.r' := by
    filter_upwards [hQ, eventually_ge_atTop (S.m + 2 * S.ν), eventually_ge_atTop 1] with n hn hn1 hn2
    obtain ⟨σ, hσ1, hσ2⟩ := h73 p S n ι (Q n) (sat S.𝔞 n) hn1 hn.1 hn.2 (sat_le hk hn2) (fin_sat hk S.fd n)
      (free_sat hk S.fd n)
    choose ρ hρ using fun g => GL_surj ((hJa hn2).trans ham) (σ g)
    have e : push (Ideal.Quotient.mk (J n)) ρ = σ := funext hρ
    exact ⟨ρ, by rw [e]; exact hσ1, by rw [e]; exact hσ2⟩
  let R : ℕ → Rep p S.B.R := fun n => if h : ∃ ρ : Rep p S.B.R,
      S.IsTameProjectorLift (Q n) (J n) (push (Ideal.Quotient.mk (J n)) ρ) ∧
      Agree (Gal S.F) _ _ (sat S.𝔞 n ⊔ pa p S.m S.𝔞) (push (Ideal.Quotient.mk (J n)) ρ) S.r' then h.choose else fun _ => 1
  have hR : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), 1 ≤ n ∧
      S.IsTameProjectorLift (Q n) (J n) (push (Ideal.Quotient.mk (J n)) (R n)) ∧
      Agree (Gal S.F) _ _ (sat S.𝔞 n ⊔ pa p S.m S.𝔞) (push (Ideal.Quotient.mk (J n)) (R n)) S.r' :=
    Nat.hyperfilter_le_atTop (((eventually_ge_atTop 1).and hev).mono fun n h => by
      simp only [R, dif_pos h.2]
      exact ⟨h.1, h.2.choose_spec⟩)
  have hsmall : ∀ j : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), J n ≤ maximalIdeal S.B.R ^ j := fun j => by
    obtain ⟨k, hk'⟩ := sat_small hk S.fd hP.dom j
    refine Nat.hyperfilter_le_atTop (((eventually_ge_atTop k).and (eventually_ge_atTop j)).mono fun n h => sup_le
      ((sat_anti _ h.1).trans hk') (Ideal.mul_le_left.trans ((Ideal.span_singleton_le_iff_mem _).2 ?_)))
    exact Ideal.pow_le_pow_right h.2 (Ideal.pow_mem_pow hpm n)
  choose ρ hρ using fun g : ℕ → G => exists_ultralimit_generalLinearGroup S.B S.fd fun n => R n (g n)
  have hat : ∀ (x : S.B.R →ₐ[OE S.E] OE S.E) (r : Rep p (OE S.E)), (∀ a ∈ S.𝔞, x a = 0) →
      AtPt (Gal S.F) _ S.r' (x : S.B.R →+* OE S.E) r → LimAt S.F ρ (x : S.B.R →+* OE S.E) r := by
    intro x r hx hr g hg j
    obtain ⟨i, hi⟩ := pt_small S.fd x j
    filter_upwards [hg, hR, hρ g i] with n hgn h hl a b
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective ((S.r' (g n)).val a b)
    have h1 := h.2.2 (g n) hgn a b ((R n (g n)).val a b) c rfl hc
    have h2 : x ((R n (g n)).val a b) = (r (g n)).val a b := by
      rw [← sub_add_cancel ((R n (g n)).val a b) c, map_add,
        hx _ (sup_le (sat_le hk h.1) Ideal.mul_le_right h1), zero_add]
      exact hr (g n) hgn a b c hc
    have h3 := hi _ (cong_map.2 (congrArg Units.val hl) a b)
    rw [map_sub, h2] at h3
    exact h3
  refine ⟨ρ, ⟨fun a ha b hb => ?_, fun j => ?_⟩, hat x₀ r₀ (fun a ha => ?_) hP.at0, hat x₁ r₁ (fun a ha => ?_) hP.at1,
    ?_, fun i => ?_⟩
  ·
    refine haus_GL fun j => ?_
    obtain ⟨n, hab, hla, hlb, han, hbn, hχ, h, hJn⟩ := ((hρ (a * b) j).and <| (hρ a j).and <| (hρ b j).and <|
      ha.and <| Eventually.and hb <| (eventually_ultralimitChi_eq_chi S.δ a).and <| hR.and (hsmall j)).exists
    rw [hab, map_mul, map_th, hla, hlb, hχ, ← map_th, ← map_mul]
    refine map_mono hJn ?_
    have := h.2.1.lift.hom (a n) han (b n) hbn
    simp only [push, ← map_th, ← map_mul] at this
    exact this
  ·
    rw [hjac]
    refine ⟨fun n => push (Ideal.Quotient.mk _) (R n), ?_, fun g _ => hρ g j⟩
    filter_upwards [hR, hsmall j] with n h hJn
    have e : push (Ideal.Quotient.mk (maximalIdeal S.B.R ^ j)) (R n) =
        push (Ideal.Quotient.factor hJn) (push (Ideal.Quotient.mk (J n)) (R n)) :=
      funext fun g => (map_factor hJn _).symm
    rw [e]
    exact ⟨push_lift (Ideal.Quotient.factor_surjective hJn) h.2.1.lift, push_unr _ h.2.1.unr⟩
  · rw [hk] at ha; exact ha.1
  · rw [hk] at ha; exact ha.2
  ·
    intro P hPV g hg
    let X : ℕ → GL (Fin p) S.B.R := fun n => if h : ∃ Y : GL (Fin p) S.B.R, ∀ h ∈ AutomorphyLiftingStatement.loc (ArtinGalois.Lift.kF S.δ S.F) (g • P),
        push (Ideal.Quotient.mk (J n)) (R n) h =
          Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (J n)) (Y * S.ρl P (g⁻¹ * h * g) * Y⁻¹)
      then h.choose else 1
    have hX : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ h ∈ AutomorphyLiftingStatement.loc (ArtinGalois.Lift.kF S.δ S.F) (g • P),
        push (Ideal.Quotient.mk (J n)) (R n) h =
          Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (J n)) (X n * S.ρl P (g⁻¹ * h * g) * (X n)⁻¹) := by
      filter_upwards [hR] with n h
      obtain ⟨Y, hY⟩ := h.2.1.std P hPV g hg
      obtain ⟨Y', rfl⟩ := GL_surj ((hJa h.1).trans ham) Y
      have hex : ∃ Z : GL (Fin p) S.B.R, ∀ h ∈ AutomorphyLiftingStatement.loc (ArtinGalois.Lift.kF S.δ S.F) (g • P),
          push (Ideal.Quotient.mk (J n)) (R n) h =
            Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (J n)) (Z * S.ρl P (g⁻¹ * h * g) * Z⁻¹) :=
        ⟨Y', fun k hk' => (hY k hk').trans (by simp [push])⟩
      simp only [X, dif_pos hex]
      exact hex.choose_spec
    obtain ⟨X', hX'⟩ := exists_ultralimit_generalLinearGroup S.B S.fd X
    refine ⟨X', fun h hh => ?_⟩
    have e : push (RingHom.id S.B.R) (S.ρl P) (g⁻¹ * h * g) = S.ρl P (g⁻¹ * h * g) := Units.ext (Matrix.ext fun _ _ => rfl)
    rw [e]
    refine haus_GL fun j => ?_
    obtain ⟨n, h1, h2, h3, hJn⟩ := ((hρ (fun _ => h) j).and <| (hX' j).and <| hX.and (hsmall j)).exists
    rw [h1, map_mul, map_mul, map_inv, h2, ← map_inv, ← map_mul, ← map_mul]
    exact map_mono hJn (h3 h hh)
  ·
    have hex : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∃ de : S.B.R × Matrix (Fin p) (Fin p) S.B.R,
        de.1 - 1 ∈ S.𝔞 ∧ Cong (J n) (de.2 * de.2) de.2 ∧
        Cong (J n) (de.2 * (R n ((Q n).φ i)).val) ((R n ((Q n).φ i)).val * de.2) ∧
        Cong (maximalIdeal S.B.R) de.2 (eb p S.B.R) ∧
        Cong (J n) (R n ((Q n).τ i)).val (1 + (de.1 - 1) • de.2) := by
      filter_upwards [hR] with n h
      obtain ⟨d, hd, e, ⟨he1, he2, he3⟩, hτ⟩ := h.2.1.loc i
      obtain ⟨E, rfl⟩ : ∃ E : Matrix (Fin p) (Fin p) S.B.R, E.map (Ideal.Quotient.mk (J n)) = e := by
        choose E hE using fun a b => Ideal.Quotient.mk_surjective (e a b)
        exact ⟨Matrix.of E, Matrix.ext hE⟩
      refine ⟨(d, E), Ideal.mul_le_right hd, ?_, ?_, fun a b => ?_, ?_⟩
      · exact cong_map.2 (by rw [Matrix.map_mul]; exact he1)
      · exact cong_map.2 (by rw [Matrix.map_mul, Matrix.map_mul]; exact he2)
      · refine (mem_maximalIdeal _).2 fun hu => ?_
        have h3 := he3 a b
        have hJ : J n ≠ ⊤ := fun e => (maximalIdeal.isMaximal S.B.R).ne_top (top_le_iff.1 (e ▸ (hJa h.1).trans ham))
        have : Nontrivial (S.B.R ⧸ J n) := Ideal.Quotient.nontrivial_iff.2 hJ
        have e : eb p (S.B.R ⧸ J n) = (eb p S.B.R).map (Ideal.Quotient.mk (J n)) := by
          rw [eb, eb, Matrix.diagonal_map (map_zero _)]
          congr 1
          funext c
          simp [apply_ite (Ideal.Quotient.mk (J n))]
        rw [e, Matrix.map_apply, Matrix.map_apply, ← map_sub] at h3
        have h4 := hu.map (Ideal.Quotient.mk (J n))
        have : IsLocalRing (S.B.R ⧸ J n) := .of_surjective' _ Ideal.Quotient.mk_surjective
        rw [IsLocalRing.ringJacobson_eq_maximalIdeal, mem_maximalIdeal] at h3
        exact h3 h4
      · refine cong_map.2 (hτ.trans ?_)
        ext a b
        simp [Matrix.one_apply, apply_ite (Ideal.Quotient.mk (J n))]
    have hde' : ∀ n, ∃ de : S.B.R × Matrix (Fin p) (Fin p) S.B.R,
        (∃ de : S.B.R × Matrix (Fin p) (Fin p) S.B.R, de.1 - 1 ∈ S.𝔞 ∧ Cong (J n) (de.2 * de.2) de.2 ∧
          Cong (J n) (de.2 * (R n ((Q n).φ i)).val) ((R n ((Q n).φ i)).val * de.2) ∧
          Cong (maximalIdeal S.B.R) de.2 (eb p S.B.R) ∧
          Cong (J n) (R n ((Q n).τ i)).val (1 + (de.1 - 1) • de.2)) →
        de.1 - 1 ∈ S.𝔞 ∧ Cong (J n) (de.2 * de.2) de.2 ∧
          Cong (J n) (de.2 * (R n ((Q n).φ i)).val) ((R n ((Q n).φ i)).val * de.2) ∧
          Cong (maximalIdeal S.B.R) de.2 (eb p S.B.R) ∧
          Cong (J n) (R n ((Q n).τ i)).val (1 + (de.1 - 1) • de.2) := fun n =>
      (em _).elim (fun h => ⟨h.choose, fun _ => h.choose_spec⟩) fun h => ⟨(0, 0), fun h' => (h h').elim⟩
    choose de hde using hde'
    obtain ⟨d, hd⟩ := ulim S.B S.fd fun n => (de n).1
    obtain ⟨e, he⟩ := exists_ultralimit_matrix S.B S.fd fun n => (de n).2
    have hall : ∀ j : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), _ := fun j =>
      (hd j).and <| (he j).and <| (hρ (fun n => (Q n).φ i) j).and <| (hρ (fun n => (Q n).τ i) j).and <|
        (hsmall j).and (hex.mono fun n h => hde n h)
    refine ⟨d, closed S.B _ fun j => ?_, e, ⟨?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨n, h1, -, -, -, -, h6, -⟩ := (hall j).exists
      have := sub_mem (Submodule.mem_sup_left (T := maximalIdeal S.B.R ^ j) h6)
        (Submodule.mem_sup_right (S := S.𝔞) h1)
      simpa using this
    · refine haus_mat fun j => ?_
      obtain ⟨n, -, h2, -, -, hJn, -, h7, -⟩ := (hall j).exists
      rw [Matrix.map_mul, ← cong_map.1 h2, ← Matrix.map_mul]
      exact cong_map.1 fun a b => hJn (h7 a b)
    · refine haus_mat fun j => ?_
      obtain ⟨n, -, h2, h3, -, hJn, -, -, h8, -⟩ := (hall j).exists
      have h3' : (ρ fun n => (Q n).φ i).val.map (Ideal.Quotient.mk (maximalIdeal S.B.R ^ j)) =
          (R n ((Q n).φ i)).val.map (Ideal.Quotient.mk (maximalIdeal S.B.R ^ j)) := congrArg Units.val h3
      rw [Matrix.map_mul, Matrix.map_mul, ← cong_map.1 h2, h3', ← Matrix.map_mul, ← Matrix.map_mul]
      exact cong_map.1 fun a b => hJn (h8 a b)
    · intro a b
      obtain ⟨n, -, h2, -, -, -, -, -, -, h9, -⟩ := (hall 1).exists
      have := sub_mem (h9 a b) (Ideal.pow_le_self one_ne_zero (h2 a b))
      rw [hjac]
      simpa using this
    · refine haus_mat fun j => ?_
      obtain ⟨n, h1, h2, -, h4, hJn, -, -, -, -, h10⟩ := (hall j).exists
      have h4' : (ρ fun n => (Q n).τ i).val.map (Ideal.Quotient.mk (maximalIdeal S.B.R ^ j)) =
          (R n ((Q n).τ i)).val.map (Ideal.Quotient.mk (maximalIdeal S.B.R ^ j)) := congrArg Units.val h4
      rw [h4', cong_map.1 fun a b => hJn (h10 a b)]
      ext a b
      simp [Matrix.one_apply, apply_ite (Ideal.Quotient.mk (maximalIdeal S.B.R ^ j)), Ideal.Quotient.eq.2 h1,
        Ideal.Quotient.eq.2 (h2 a b)]

end ArtinGaloisProofs.UltralimitLink

namespace ArtinGalois.DeformationLinkStatements
theorem n_b74_holds : N_b74 := fun _ h73 p _ S x₀ x₁ r₀ r₁ ι _ Q hP hQ =>
  ArtinGaloisProofs.UltralimitLink.main h73 S x₀ x₁ r₀ r₁ ι Q hP hQ
end ArtinGalois.DeformationLinkStatements
