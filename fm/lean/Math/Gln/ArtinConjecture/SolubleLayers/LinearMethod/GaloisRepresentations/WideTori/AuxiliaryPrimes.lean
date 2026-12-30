import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.KuriharaFormsDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.GoodPrimes
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.AuxiliarySets
noncomputable section
namespace ArtinSoluble.L.Rep.WideToriPoints
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
open ArtinSoluble.R.Moduli (Fresh)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ R ι : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing R]
  {S T : Lev D.K} (x : 𝔸 D.B Λ S →+* R) {Q : ι → Marked p} {g : D.GK} {w : Place p}

theorem exists_cl : ∃ χ : Cl D.K.toSubgroup S.S →* Rˣ, ∀ g, χ (toCl _ _ g) = chi x g :=
  ⟨(Units.map x.toMonoidHom).comp (((S.edge D.B).univ Λ).comp (Torus.ofCl _ _).toMonoidHom), fun _ => rfl⟩

theorem ell_conj_eq_inv (g : D.GK) : D.B.ellRestrict D.K (D.cK g) = (D.B.ellRestrict D.K g)⁻¹ := show D.B.ell (D.c * g * D.c⁻¹) = -D.B.ell g by
  simp [D.B.ell_conj, Base.sign, show D.c ∉ D.B.LimitFieldOfE from D.E_eq ▸ D.c_notMem_E]

theorem mem_D (hw : w ∈ pPlaces p) (h : g.1 ∈ w.I) : toTorus _ S.S g ∈ (S.edge D.B).D :=
  Subgroup.mem_iSup_of_mem w (Subgroup.mem_iSup_of_mem hw ⟨g, h, rfl⟩)

theorem chi_ne_one [Nontrivial R] (h : toTorus _ S.S g ∈ (S.edge D.B).D) (n : D.B.ellRestrict D.K g ≠ 1) : chi x g ≠ 1 := fun e => by
  refine (((S.edge D.B).isUnit_of_sub_mem (Λ := Λ) h (by rwa [Base.edge_ℓ, Base.HasEll.ellOn_apply])
    (x := .of Λ (toTorus _ S.S g) - 1) (by rw [sub_self]; exact zero_mem _)).map x).ne_zero ?_
  simp only [map_sub, map_one, sub_eq_zero]
  exact congrArg Units.val e

theorem at_notMem (𝔫 : Ideal (𝔸 D.B Λ S)) [m : 𝔫.IsMaximal] (h : chi (Ideal.Quotient.mk 𝔫) g ≠ 1) {P : Λ[X]} (hP : P.coeff 0 = 1) :
    at' D.B S g P ∉ 𝔫 := fun e =>
  h <| Units.ext <| Lead.eq_one_of_aeval (p := p) ((Ideal.Quotient.mk 𝔫).comp (algebraMap (Iwasawa Λ (Torus D.K.toSubgroup S.S)) _))
    (fun _ k => Ideal.Quotient.eq_zero_iff_mem.2 ((IsAdicComplete.le_jacobson_bot ((S.edge D.B).𝕀 Λ)).trans (sInf_le ⟨bot_le, m⟩)
      (Ideal.mem_map_of_mem _ (Edge.algebraMap_mem_I _ k)))) (toTorus _ S.S g) P (hP ▸ isUnit_one)
    (by rw [RingHom.comp_apply, ← aeval_algebraMap_apply]; exact Ideal.Quotient.eq_zero_iff_mem.2 e)

theorem isUnit_at (h : toTorus _ S.S g ∈ (S.edge D.B).D) (n : D.B.ell g ≠ 0) {P : Λ[X]} (hP : P.coeff 0 = 1) : IsUnit (at' D.B S g P) :=
  by_contra fun u => let ⟨𝔫, _, m⟩ := exists_max_ideal_of_mem_nonunits u; at_notMem 𝔫 (chi_ne_one _ h n) hP m

theorem conj_iff {g} (h : g ∈ D.F) (y) : g * y * g⁻¹ ∈ D.K.toSubgroup ↔ y ∈ D.K.toSubgroup :=
  ⟨fun e => by simpa [mul_assoc] using D.conj_mem_K (inv_mem h) e, D.conj_mem_K h⟩

theorem rich_conjStable_auxiliaryPrimes [Nontrivial R] :
    Aux.Rich D.K.toSubgroup (Subtype.val '' {a : D.GK | D.B.ellRestrict D.K a ≠ 1 ∧ chi x a ≠ 1 ∧ chi x (D.cK a) ≠ 1}) := by
  have hw := D.B.place_mem 1
  obtain ⟨g, g0, g1, g2, g3⟩ : ∃ g : D.GK, eps p g = 1 ∧ toTorus _ S.S g ∈ (S.edge D.B).D ∧ toTorus _ S.S (D.cK g) ∈ (S.edge D.B).D ∧
      D.B.ellRestrict D.K g ≠ 1 := by
    obtain ⟨y, i, k, n⟩ := D.B.exists_ell_ne D.K hw
    have c {w : Place p} {g : D.GK} (h : g.1 ∈ w.I) : (D.cK g).1 ∈ (D.c • w).I := by simpa [Place.mem_I_smul, mul_assoc] using h
    refine ⟨⟨y, k⟩ / D.cK ⟨y, k⟩, by simp, ?_, ?_, ?_⟩ <;> simp only [_root_.map_div]
    · exact div_mem (mem_D hw i) (mem_D (by simpa) (c (g := ⟨y, k⟩) i))
    · exact div_mem (mem_D (by simpa) (c (g := ⟨y, k⟩) i)) (mem_D (by simpa) (c (c (g := ⟨y, k⟩) i)))
    · rw [ell_conj_eq_inv, div_ne_one]; exact fun e => n (CharZero.eq_neg_self_iff.1 e)
  have inf {g : D.GK} (h : toTorus _ S.S g ∈ (S.edge D.B).D) (n : D.B.ellRestrict D.K g ≠ 1) : ¬ IsOfFinOrder (chi x g) := fun o => by
    obtain ⟨k, k0, e⟩ := o.exists_pow_eq_one
    refine chi_ne_one x (g := g ^ k) ?_ ?_ ?_ <;> rw [map_pow]
    exacts [pow_mem h _, fun e => n (isOfFinOrder_iff_pow_eq_one.2 ⟨k, k0, e⟩).eq_one', e]
  have ev {G : Type} [CommGroup G] (f : D.GK →* G) (n : ¬ IsOfFinOrder (f g)) (a) : ∀ᶠ i : ℤ in .cofinite, f (a * g ^ i) ≠ 1 :=
    (Lead.eventually_inf n (f a)).mono fun i h e => h (by rw [← map_zpow, ← map_mul, e]; exact .one)
  have ev (a) := (ev (D.B.ellRestrict D.K).toMonoidHom (g3 ·.eq_one') a).and ((ev (chi x) (inf g1 g3) a).and
    (ev ((chi x).comp D.cK.toMonoidHom) (inf (g := D.cK g) g2 (by rwa [ell_conj_eq_inv, inv_ne_one])) a))
  refine .of_mul fun a ha => ?_
  obtain ⟨n, e, e'⟩ := ((ev 1).and (ev ⟨a, ha.1⟩)).exists
  exact ⟨g.1 ^ n, Subgroup.zpow_mem _ (by exact ⟨g.2, g0⟩) n, ⟨_, e, one_mul _⟩, _, e', rfl⟩

theorem exists_aux [Nontrivial R] (le : S.S ⊆ T.S) : ∃ Z, Fresh D.toR T.S Z ∧ D.CStable Z ∧ Aux.Onto D.K.toSubgroup ℤ_[p] T.S Z ∧
    ∀ w ∈ Z, ∀ φ : D.GK, w.IsFrob D.K φ → D.B.ell φ ≠ 0 ∧ chi x φ ≠ 1 := by
  have sub (Z : Set (Place p)) : Z ⊆ primesOf D.Kc Z := fun w hw => ⟨w, hw, 1, one_mem _, one_smul _ _⟩
  have hU := isPrimeSet_primesOf D.Kc.toSubgroup T.level.finite
  obtain ⟨Z, aux, deep, onto⟩ := Aux.exists_onto D.p_ne_two D.K_complex ⟨hU.mono D.setting_le_conjugationFixedField, T.level.pPlaces_subset.trans (sub _)⟩ (rich_conjStable_auxiliaryPrimes x)
  have hZ := isPrimeSet_primesOf D.Kc.toSubgroup aux.primeSet.finite
  have avoid : ∀ w ∈ primesOf D.Kc Z, w.IsDeep D.K ∧ ∀ g : 𝔾 p, g • w ∉ T.S := by
    rintro _ ⟨w, hw, g, hg, rfl⟩
    exact ⟨(deep w hw).conj (conj_iff (D.basicData_Kc_le_F hg)), fun k m => aux.avoid w hw (k * g) (sub _ (by rwa [mul_smul]))⟩
  have out (w) (m) : w ∉ S.S := fun h => (avoid w m).2 1 (by rw [one_smul]; exact le h)
  have key (w) (m : w ∈ primesOf D.Kc Z) (φ : D.GK) (hφ : w.IsFrob D.K φ) : D.B.ellRestrict D.K φ ≠ 1 ∧ chi x φ ≠ 1 := by
    have o := out w m
    obtain ⟨w, hw, g, hg, rfl⟩ := m
    obtain ⟨q, -, ⟨k, hk, rfl⟩, q3, -, ⟨_, ⟨a, a1, rfl⟩, -, a3⟩, -⟩ := aux.frob w hw
    replace hg : g * k ∈ D.Kc := mul_mem hg (D.setting_le_conjugationFixedField hk)
    simp only [← mul_smul] at hφ o
    generalize g * k = g at hφ o hg
    have eq {S a b} (ha : a ∈ D.K.toSubgroup) (h : a⁻¹ * b ∈ ramKer D.K S) : cl D.K S b = cl D.K S a := by
      simpa only [mul_inv_cancel_left, cl_eq_one_of_mem_ramKer h, mul_one] using cl_mul (S := S) ha (ramKer_le D.K _ h)
    have c := congrArg (Cl.conj (S := S.S) g (fun y => (conj_iff (D.basicData_Kc_le_F hg) y).2)
      fun w m => by simpa only [inv_smul_smul] using hU.stable _ (inv_mem hg) _ (sub _ (le m))) (eq a.2 a3)
    rw [Cl.conj_cl _ _ q3.isFrob.1, Cl.conj_cl _ _ a.2,
      eq φ.2 (I_le_ramKer _ o (hφ.isFrob_iff.1 (q3.isFrob.conj (conj_iff (D.basicData_Kc_le_F hg)))))] at c
    obtain ⟨k, b, e, b1, b2⟩ : ∃ k b : D.GK, g * a * g⁻¹ = (k * b * k⁻¹).1 ∧ D.B.ellRestrict D.K b ≠ 1 ∧ chi x b ≠ 1 := by
      obtain h | h := D.mem_Kc.1 hg
      · exact ⟨⟨g, h⟩, a, rfl, a1.1, a1.2.1⟩
      · exact ⟨D.cK ⟨_, h⟩, D.cK a, by simp [mul_assoc], by rw [ell_conj_eq_inv, inv_ne_one]; exact a1.1, a1.2.2⟩
    rw [e, cl_coe, cl_coe, map_mul, map_mul, map_inv, mul_inv_cancel_comm] at c
    obtain ⟨χ, hχ⟩ := exists_cl x
    have := congrArg (D.B.ellOn (toCl D.K.toSubgroup S.S)) c
    rw [Base.HasEll.ellOn_apply, Base.HasEll.ellOn_apply] at this
    exact ⟨this.trans_ne b1, by rwa [← hχ, c, hχ]⟩
  refine ⟨_, ⟨hZ.mono D.setting_le_conjugationFixedField, fun w m => ⟨?_, avoid w m⟩⟩, hZ.stable _ D.conjugation_mem_conjugationFixedField, (onto.anti T.level.stable (sub _)).mono (sub _), key⟩
  obtain ⟨φ, hφ⟩ := w.exists_isFrob D.K
  exact ⟨fun h => out w m (S.level.pPlaces_subset h), φ, hφ.mem_D, Lead.goodElt_of_ell hφ.1 (key w m ⟨φ, hφ.1⟩ hφ).1⟩

theorem triv_of {a : Cl D.K.toSubgroup S.S →ₜ* Multiplicative ℤ_[p]} (h : ∀ g : D.GK, g.1 ∈ w.D → a (toCl _ _ g) = 1) :
    ∀ g ∈ w.D, a (cl _ _ g) = 1 := fun g m => by
  unfold cl; split_ifs
  exacts [h _ m, map_one a]

theorem exists_tame [IsLocalRing R] (hT : D.IsGoodModulus T.S) (h : S.S ⊆ T.S)
    (hQ : IsNew D.K (pPlaces p) Q) (hm : ∀ i, (Q i).w ∈ T.S) {Z} (hZ : IsPrimeSet D.K.toSubgroup Z) :
    ∃ T' : Lev D.K, T.S ⊆ T'.S ∧ D.IsGoodModulus T'.S ∧ D.CStable (T'.S \ T.S) ∧
      AreTame T' (Sum.elim (fun i => (Q i).τ) fun i => (Q i).φ) ∧
      ∀ w ∈ T'.S \ T.S, w ∉ Z ∧ ∀ φ : D.GK, w.IsFrob D.K φ → D.B.ell φ ≠ 0 ∧
        ∀ P : Λ[X], P.coeff 0 = 1 → IsUnit (x (at' D.B S φ P)) := by
  obtain ⟨𝔫, _, le⟩ := ((maximalIdeal R).comap x).exists_le_maximal Ideal.IsPrime.ne_top'
  obtain ⟨Y, fr, c, onto, k⟩ := exists_aux (T := Lead.add T hZ) (Ideal.Quotient.mk 𝔫) (h.trans Set.subset_union_left)
  refine ⟨Lead.add T fr.primeSet, Set.subset_union_left, fr.isGoodModulus hT, ?_⟩
  rw [show (Lead.add T fr.primeSet).S \ T.S = Y from Set.union_diff_cancel_left fun w m => fr.notMem m.2 (.inl m.1)]
  refine ⟨c, fun i => ?_, fun w m => ⟨fun z => fr.notMem m (.inr z), fun φ hφ => (k w m φ hφ).imp_right fun n P hP =>
    by_contra fun u => at_notMem 𝔫 n hP (le u)⟩⟩
  obtain ⟨a, a1, a2, a3⟩ := Lead.exists_coord (S := ⟨_, isLevel_pPlaces _⟩) (V := Lead.add T fr.primeSet) (Lead.full D.K) onto
    Set.subset_union_right hQ (fun i => .inl (hm i)) i fun i _ => .inl (hm i)
  exact ⟨a, fun v hv => triv_of (a3 v hv), a1, a2⟩

end ArtinSoluble.L.Rep.WideToriPoints
