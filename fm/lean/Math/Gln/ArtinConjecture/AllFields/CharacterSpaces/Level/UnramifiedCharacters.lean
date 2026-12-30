import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Sheet.LevelChange₄
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O R R' : Type}
  [CommRing O] [IsCoef p O] [CommRing R] [CommRing R']

open Polynomial in
theorem reflect_prod {ι : Type} (s : Finset ι) (a : ι → R) :
    reflect s.card (∏ i ∈ s, (1 - Polynomial.C (a i) * X)) = ∏ i ∈ s, (X - Polynomial.C (a i)) := by
  have d (i) : (1 - Polynomial.C (a i) * X).natDegree ≤ 1 := by compute_degree
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.card_cons, add_comm,
      reflect_mul _ _ (d i) ((natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i _ => d i).trans (by simp))), ih]
    simp

open Polynomial in
theorem reflect_univ (a : Fin N → R) : reflect N (∏ i, (1 - Polynomial.C (a i) * X)) = ∏ i, (X - Polynomial.C (a i)) := by
  simpa using reflect_prod .univ a

open Polynomial in
theorem exists_roots (J : Ideal R) [IsAdicComplete J R] {P : R[X]} (h0 : P.coeff 0 = 1 ∧ P.natDegree ≤ N) {a : Fin N → R}
    (ha : ∀ i j, i ≠ j → IsUnit (a i - a j))
    (h : P.map (Ideal.Quotient.mk J) = ∏ i, (1 - Polynomial.C (Ideal.Quotient.mk J (a i)) * X)) :
    ∃ b : Fin N → R, (∀ i, b i - a i ∈ J) ∧ P = ∏ i, (1 - Polynomial.C (b i) * X) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨a, by simp, Subsingleton.elim _ _⟩
  have hd : (reflect N P).natDegree ≤ N := natDegree_reflect_le.trans (max_le le_rfl h0.2)
  have hm : (reflect N P).Monic := monic_of_natDegree_le_of_coeff_eq_one N hd (by simpa using h0.1)
  have hq : (reflect N P).map (Ideal.Quotient.mk J) = Lagrange.nodal .univ fun i => Ideal.Quotient.mk J (a i) := by
    rw [← reflect_map, h, reflect_univ]; rfl
  have k (i) : ∃ b, (reflect N P).IsRoot b ∧ b - a i ∈ J := by
    refine HenselianRing.is_henselian _ hm _ ?_ ?_
    · rw [← Ideal.Quotient.eq_zero_iff_mem, ← eval_map_apply, hq, Lagrange.eval_nodal]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    · rw [← eval_map_apply, ← derivative_map, hq,
        Lagrange.eval_nodal_derivative_eval_node_eq (v := fun i => Ideal.Quotient.mk J (a i)) (Finset.mem_univ i), Lagrange.eval_nodal]
      exact IsUnit.prod_iff.2 fun j hj => (ha i j (Finset.ne_of_mem_erase hj).symm).map (Ideal.Quotient.mk J)
  choose b hb hJ using k
  have := isLocalHom_of_le_jacobson_bot J (IsAdicComplete.le_jacobson_bot J)
  have e : reflect N P = ∏ i, (X - Polynomial.C (b i)) := by
    refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) hm
      (Fintype.prod_dvd_of_coprime (fun i j ne => isCoprime_X_sub_C_of_isUnit_sub ?_) fun i => dvd_iff_isRoot.2 (hb i)) (by simpa using hd)
    refine isUnit_of_map_unit (Ideal.Quotient.mk J) _ ?_
    rw [map_sub, Ideal.Quotient.eq.2 (hJ i), Ideal.Quotient.eq.2 (hJ j)]
    exact (ha i j ne).map (Ideal.Quotient.mk J)
  rw [← reflect_univ] at e
  exact ⟨b, hJ, by simpa only [reflect_reflect] using congrArg (reflect N) e⟩

open Polynomial in
theorem roots_unique {a b : Fin N → R} (h : ∏ i, (1 - Polynomial.C (a i) * X) = ∏ i, (1 - Polynomial.C (b i) * X)) (i)
    (hu : ∀ j, i ≠ j → IsUnit (a i - b j)) : a i = b i := by
  have e := congrArg (fun P => (reflect N P).eval (a i)) h
  simp only [reflect_univ, eval_prod, eval_sub, eval_X, eval_C] at e
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at e
  exact sub_eq_zero.1 ((IsUnit.prod_iff.2 fun j hj => hu j (Finset.ne_of_mem_erase hj).symm).mul_left_eq_zero.1 e.symm)

theorem ker_eq_bot [IsLocalRing R] [IsNoetherianRing R] {q : R →+* R'} (hq : Function.Surjective q) {t : Fin N → R}
    (ht : ∀ i, t i ∈ maximalIdeal R)
    (reg : ∀ s, ∀ i ∉ s, ∀ r, q (t i) * r ∈ (Ideal.span (t '' s)).map q → r ∈ (Ideal.span (t '' s)).map q) (s : Set (Fin N))
    (h : RingHom.ker q ≤ Ideal.span (t '' s)) : RingHom.ker q = ⊥ := by
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty => simpa using h
  | @insert i s hi _ ih =>
    refine ih (Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _) fun r hr => ?_)
    rw [Set.image_insert_eq] at h
    obtain ⟨c, j, hj, rfl⟩ := Ideal.mem_span_insert.1 (h hr)
    have e : q (t i) * q c = -q j := by rw [RingHom.mem_ker, map_add, map_mul] at hr; linear_combination hr
    obtain ⟨d, hd, hc⟩ := (Ideal.mem_map_iff_of_surjective q hq).1 (reg s i hi (q c) (e ▸ neg_mem (Ideal.mem_map_of_mem q hj)))
    exact Submodule.mem_sup.2 ⟨d * t i + j, add_mem (Ideal.mul_mem_right _ _ hd) hj, t i * (c - d),
      Ideal.mul_mem_mul (ht i) (by simp [hc]), by ring⟩

theorem exists_quot [IsLocalRing R] {J : Ideal R} (ne : J ≠ ⊤) : ∃ (X : Type) (_ : CommRing X) (_ : IsLocalRing X) (π : R →+* X),
    IsLocalHom π ∧ Function.Surjective π ∧ RingHom.ker π = J :=
  have := Ideal.Quotient.nontrivial_iff.2 ne
  have su := Ideal.Quotient.mk_surjective (I := J)
  ⟨_, _, .of_surjective' _ su, _, .of_surjective _ su, su, J.mk_ker⟩

def ones (J : Ideal R) : Subgroup Rˣ := (Units.map (Ideal.Quotient.mk J).toMonoidHom).ker

theorem mem_ones {J : Ideal R} {u : Rˣ} : u ∈ ones J ↔ (u : R) - 1 ∈ J := Units.ext_iff.trans Ideal.Quotient.eq

theorem div_mem_ones {J : Ideal R} {u v : Rˣ} : u / v ∈ ones J ↔ (u : R) - v ∈ J :=
  (MonoidHom.div_mem_ker_iff _).trans (Units.ext_iff.trans Ideal.Quotient.eq)

variable {M : Type} [CommGroup M] {w v : Place p} {φ ψ g : 𝔾 p}

theorem loc_mem_of_frob (hφ : w.IsFrob F.G φ) {K : Subgroup T.H} (hK : IsClosed (K : Set T.H)) (hI : ∀ g ∈ w.I, T.loc w g ∈ K)
    (h : T.loc w φ ∈ K) (hg : g ∈ w.D ⊓ F.G) : T.loc w g ∈ K := by
  have cl : IsClosed ((w.D ⊓ F.G : Subgroup (𝔾 p)) : Set (𝔾 p)) := w.isClosed_D.inter F.K.isClosed
  obtain ⟨g, h, rfl⟩ := hφ.D_le (K := F.K) (H := (K.comap (T.locHom w).toMonoidHom).map (Subgroup.subtype _))
    (cl.isClosedMap_subtype_val _ (hK.preimage (T.locHom w).continuous))
    (fun g hg => ⟨⟨g, w.I_le_D hg.1, hg.2⟩, hI g hg.1, rfl⟩) ⟨⟨φ, hφ.mem_D, hφ.mem⟩, h, rfl⟩ hg
  exact h

theorem frob_eq (χ : T.H →* M) (hI : ∀ g ∈ w.I, χ (T.loc w g) = 1) (e : F.prime w = F.prime v) (hφ : w.IsFrob F.G φ)
    (hψ : v.IsFrob F.G ψ) : χ (T.loc v ψ) = χ (T.loc w φ) := by
  obtain ⟨g, hg, rfl⟩ := F.prime_eq_iff.1 e
  have h := hφ.isFrob_iff.1 (hψ.smul hg)
  rw [← T.loc_smul (w := v) hg, ← mul_inv_cancel_left φ (g * ψ * g⁻¹), T.loc_mul ⟨hφ.mem_D, hφ.mem⟩ ⟨Place.I_le_D _ h.1, h.2⟩,
    map_mul, hI _ h.1, mul_one]

theorem eq_one_of_frob (J : Ideal R) [IsHausdorff J R] (hp : (p : R) ∈ J) (χ : T.H →* Rˣ) (hJ : ∀ a, χ a ∈ ones J)
    (hφ : w.IsFrob F.G φ) (hI : ∀ g ∈ w.I, χ (T.loc w g) = 1) (h : χ (T.loc w φ) = 1) (hg : g ∈ w.D ⊓ F.G) : χ (T.loc w g) = 1 := by
  refine Units.ext (eq_of_forall_mk_eq J fun k => Ideal.Quotient.eq.2 (mem_ones.1 ?_))
  obtain ⟨U, hU⟩ := AdicCont.of_sub_one_mem hp (fun a => mem_ones.1 (hJ a)) k
  exact loc_mem_of_frob hφ (K := (ones (J ^ k)).comap χ)
    (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono (H₁ := U) (fun a ha => mem_ones.2 (hU a ha)) U.isOpen))
    (fun g hg => by simp [hI g hg]) (by simp [h]) hg

theorem exists_deg (v : T.primes) : ∃ d : T.H →* Multiplicative ℤ_[p], (∀ w g, v.1 ≠ F.prime w → d (T.loc w g) = 1) ∧
    (∀ w : Place p, ∀ g ∈ w.I, d (T.loc w g) = 1) ∧ ∀ φ, v.1.place.IsFrob F.G φ → d (T.loc v.1.place φ) = .ofAdd 1 := by
  obtain ⟨f, hI, hφ⟩ := Cheb.exists_unramChar F.K v.1.place
  obtain ⟨d, hd⟩ : ∃ d : v.1.H →* Multiplicative ℤ_[p], ∀ g, d (toCl _ _ g) = f g :=
    ⟨QuotientGroup.lift _ f.toMonoidHom fun g hg => IsFiniteZpModule.eq_one fun U =>
      clKer_le_comap_open (S := .univ) f U (IsFiniteZpModule.exists_pow_mem U) (by simp) hg, fun _ => rfl⟩
  have h1 (w g) (ne : v.1 ≠ F.prime w) : d (T.proj v (T.loc w g)) = 1 := by rw [Fld.Lev.loc, T.proj_incl_of_ne ne, map_one]
  have h2 (g) (hg : g ∈ v.1.D) : d (T.proj v (T.loc v.1.place g)) = f ⟨g, hg⟩ := by rw [T.loc_place, T.proj_incl, cl_of_mem hg, hd]
  refine ⟨d.comp (T.proj v).toMonoidHom, h1, fun w g hg => ?_, fun φ h => (h2 φ ⟨h.mem_D, h.mem⟩).trans (hφ _ h)⟩
  by_cases e : v.1 = F.prime w
  swap; · exact h1 _ _ e
  have hi : F.mover w * g * (F.mover w)⁻¹ ∈ v.1.place.I := by rw [e, ← F.mover_smul]; exact Place.conj_mem_I_smul.2 hg
  rw [← T.loc_smul (F.mover_mem w), F.mover_smul, ← e]
  by_cases m : F.mover w * g * (F.mover w)⁻¹ ∈ v.1.D
  · exact (h2 _ m).trans (hI _ hi)
  · rw [T.loc_of_not_mem_D m, map_one]

variable (S T) in
abbrev New := {v : T.primes // v.1.place ∉ S}

theorem exists_extend (le : S ≤ T) (χ : S.H →* M) (ν : New S T → Multiplicative ℤ_[p] →* M) (ht : ∀ a, IsOfFinOrder a → χ a = 1) :
    ∃ η : T.H →* M, (∀ a, η (S.mapH T le_rfl a) = χ a) ∧ (∀ w ∉ S, ∀ g ∈ w.I, η (T.loc w g) = 1) ∧
      (∀ (v : New S T) φ, v.1.1.place.IsFrob F.G φ → η (T.loc v.1.1.place φ) = ν v (.ofAdd 1)) ∧ ∀ a, IsOfFinOrder a → η a = 1 := by
  classical
  choose d h1 h2 h3 using exists_deg (T := T)
  obtain ⟨η, hη⟩ : ∃ η : T.H →* M, ∀ a, η a = χ (T.mapH S le_rfl a) * ∏ v, ν v (d v.1 a) :=
    ⟨χ.comp (T.mapH S le_rfl).toMonoidHom * ∏ v, (ν v).comp (d v.1), fun a => by simp⟩
  have z (w g) (hw : w ∉ S) : T.mapH S le_rfl (T.loc w g) = 1 := by
    by_cases hT : w ∈ T
    swap; · rw [T.loc_of_not_mem hT, map_one]
    by_cases hg : g ∈ F.G
    · rw [T.levelNormHom_loc S _ hT hg, S.loc_of_not_mem hw]
    · rw [T.loc_of_not_mem_D fun h => hg h.2, map_one]
  refine ⟨η, fun a => ?_, fun w hw g hg => by simp [hη, z w g hw, h2 _ w g hg], fun v φ hφ => ?_, fun a ha => ?_⟩
  · have k (v : New S T) : d v.1 (S.mapH T le_rfl a) = 1 := by
      refine DFunLike.congr_fun (S.hom_ext (f := (d v.1).comp (S.mapH T le_rfl).toMonoidHom) (f' := 1) fun w hw g hg => ?_) a
      exact (congrArg (d v.1) (S.levelNormHom_loc T _ hw hg.2)).trans (h1 _ _ _ fun e => v.2 (S.mem_primes.1 (by rw [e]; simpa)))
    rw [hη, S.levelNormHom_levelNormHom T S _ _ fun w h => le h.1]; simp [k]
  · rw [hη, z _ _ v.2, map_one, one_mul, Fintype.prod_eq_single v, h3 _ _ hφ]
    intro u ne
    rw [h1 _ _ _ fun e => ne (Subtype.ext (Subtype.ext (e.trans (F.prime_place _)))), map_one]
  · rw [hη, ht (T.mapH S le_rfl a) ((T.mapH S le_rfl).toMonoidHom.isOfFinOrder ha)]
    simp [fun v => ((d v).isOfFinOrder ha).eq_one']

end ArtinAllFields.Sheet.LevelChange₄
