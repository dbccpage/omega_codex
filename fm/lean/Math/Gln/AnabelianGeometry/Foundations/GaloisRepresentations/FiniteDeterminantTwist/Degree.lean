import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteDeterminantTwist.Normalization
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Weights.TraceLinearity
noncomputable section
open Classical Matrix
namespace PadicSections.G.PurityGeneralLinear
open HE FunctionFieldLanglands LocalSystemEquidistribution SimpleSystemsOnChart GeometricEquivalenceCharacter SystemDescentIntertwiner ArtinSchreierMonodromy DegreeCharacterDensity
theorem dg_of_forall_isOfFinOrder_eq_pow {K : Type} [Field K] {C : CoordinateChart K} (hp : C.p.Prime) {g : GK K} {n : ℕ}
    (hg : ∀ x : Cl K, IsOfFinOrder x → g x = x ^ (C.p ^ C.f) ^ n) : HasDegreeOnConstants C g n := by
  rintro x ⟨M, hM, hx⟩
  rw [pow_mul]
  by_cases x0 : x = 0
  · rw [x0, map_zero, zero_pow (pow_ne_zero _ (pow_ne_zero _ hp.ne_zero))]
  have := Nat.one_lt_pow (by omega : M ≠ 0) hp.one_lt
  refine hg x (isOfFinOrder_iff_pow_eq_one.2 ⟨C.p ^ M - 1, by omega, mul_right_cancel₀ x0 ?_⟩)
  rw [← pow_succ, Nat.sub_add_cancel this.le, hx, one_mul]
theorem finiteDeterminantTwist_of_nonempty_places (hne : ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K → Nonempty (P ka K))
    (hc : HCh) (hp : Pts) (hD : CurveAsChartDictionary) (h1 : WeightZeroRankOne) : K0 := by
  intro ka K _ _ _ _ l _ sq r hK hl hsq σ
  refine ⟨⟨⟨MonoidHom.toHomUnits ⟨⟨fun g => (σ.ρ g⁻¹).valᵀ, by simp⟩, fun g g' => by dsimp only; rw [_root_.mul_inv_rev, map_mul, Units.val_mul, transpose_mul]⟩,
    (σ.cont.comp continuous_inv).matrix_transpose, σ.fin.imp fun E h => ⟨h.1, fun g i j => h.2 _ j i⟩⟩, fun _ => rfl⟩, fun r' τ => ?_, fun hR => ?_⟩
  · refine ⟨⟨MonoidHom.toHomUnits ⟨⟨fun g => reindex finProdFinEquiv finProdFinEquiv (kroneckerMap (· * ·) (σ.ρ g).val (τ.ρ g).val), by simp⟩, fun g g' => by
      simp [mul_kronecker_mul, submatrix_mul_equiv]⟩, continuous_matrix fun i j => (σ.cont.matrix_elem _ _).mul (τ.cont.matrix_elem _ _), ?_⟩, fun _ => rfl⟩
    obtain ⟨E, _, hE⟩ := σ.fin
    obtain ⟨E', _, hE'⟩ := τ.fin
    exact ⟨E ⊔ E', inferInstance, fun g i j => mul_mem (le_sup_left (b := E') (hE _ _ _)) (le_sup_right (b := E') (hE' _ _ _))⟩
  obtain ⟨V₀⟩ := hne ka K hK
  obtain ⟨C, h⟩ := hc ka K (insert V₀.1 (σ.Ram ka)) hK (hR.insert _) ⟨_, Set.mem_insert _ _, V₀.2.2⟩
  have := Fact.mk h.1
  have := Fintype.ofFinite ka
  have : CharP ka C.p := charP_of_card_eq_prime_pow (f := C.f) (by rw [← h.2.1, Nat.card_eq_fintype_card])
  have lp : l ≠ C.p := fun e => hl (by rw [e]; exact CharP.cast_eq_zero _ _)
  let R : Sys C l (insert V₀.1 (σ.Ram ka)) := ⟨1, r, le_rfl, σ.ρ.comp (ConstantExtensionFixingSubgroup C 1).subtype,
    fun i j => (σ.cont.matrix_elem i j).comp continuous_subtype_val, σ.fin.imp fun _ e => ⟨e.1, fun _ => e.2 _⟩,
    fun s hs n g hg => by
      obtain ⟨V, hV⟩ := ConstantExtensionBaseChange.exists_place_below_eq h hs
      exact not_not.1 (fun u : ¬ σ.Unr V => n (Or.inr ⟨V, hV.symm, u⟩)) s hV g hg⟩
  obtain ⟨k, kb, A, _, _, _, _, _, _, i, S', a, φ, hb, -, -, d3, -, -, -, d5, -, d7⟩ := dic h hp hD lp (le_refl 1) Set.finite_empty
  have m := mem_constantExtensionSubgroup_one h
  let ι : GK K →* FractionFieldGaloisGroup A := i.symm.toMulEquiv.toMonoidHom.comp ((MonoidHom.id _).codRestrict _ m)
  have i0 : ∀ g, (i (ι g)).1 = g := fun g => congrArg Subtype.val (i.apply_symm_apply _)
  have i1 : Continuous ι := i.symm.continuous.comp (continuous_id.subtype_mk m)
  have i2 : Function.Surjective ι := fun g => ⟨i g, i.symm_apply_apply g⟩
  have i3 : ∀ g, (sy i R dvd_rfl).ρ (ι g) = σ.ρ g := fun g => congrArg σ.ρ (i0 g)
  obtain ⟨L, l1, l2, -⟩ := (lin_holds l A).2.1 (sy i R dvd_rfl)
  have l1 := fun j : Fin L.length => l1 L[j] (List.getElem_mem _)
  choose e e1 e2 using fun j : Fin L.length => GeometricDeterminant.geo_det h1 hb d5 L[j] fun z hz g hg => (l1 j).2.1 ((d7 R dvd_rfl).1 z hz g hg)
  choose T la t1 t2 t3 t4 using fun j : Fin L.length => exists_twist_det_isOfFinOrder h (l1 j).1.1 ⟨L[j].ρ.comp ι, (continuous_matrix L[j].cont).comp i1, L[j].fin.imp fun _ e => ⟨e.1, fun _ => e.2 _⟩⟩
    (e1 j) (fun w hw => e2 j _ ((d3 _).2 ((i0 w).symm ▸ hw))) ((congrArg _ (i2.range_comp fun g => (L[j].ρ g).val)).trans (l1 j).1.2)
  have un : ∀ j (V : P ka K), σ.Unr V → (T j).Unr V := fun j V u s hs g hg => by
    have a := t4 j g 0 fun x hx => by simpa using (inert_bar h lp (fun t => V.2.2 (by rw [← hs, t]; rfl)) hg).2 x hx
    have b : L[j].ρ (ι g) = 1 := (l1 j).2.1 ((i3 g).trans (u s hs g hg))
    rw [pow_zero, one_smul] at a
    rw [← inv_eq_one, ← map_inv, ← Units.ext a, map_inv, inv_eq_one]
    exact b
  refine ⟨_, _, T, la, fun j => ⟨⟨(l1 j).1.1, hR.subset ?_, t2 j, t3 j⟩, t1 j, un j⟩, fun g n hg => ?_⟩
  · rintro _ ⟨V, rfl, u⟩
    exact ⟨V, rfl, mt (un j V) u⟩
  · rw [h.2.1] at hg
    have := l2 (ι g⁻¹)
    rw [← Fin.prod_univ_fun_getElem, i3] at this
    exact this.trans (Finset.prod_congr rfl fun j _ => congrArg charpoly (t4 j g n (dg_of_forall_isOfFinOrder_eq_pow h.1 hg)))
end PadicSections.G.PurityGeneralLinear
