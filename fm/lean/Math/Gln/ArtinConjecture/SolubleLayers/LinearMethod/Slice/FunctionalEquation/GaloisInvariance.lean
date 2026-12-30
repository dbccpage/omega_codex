import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.FunctionalEquation.AnticyclotomicTorus
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.EulerFactors
noncomputable section
namespace ArtinSoluble.L.SliceTheory.SliceFunctionalEquation
open Function KuriharaNumbers
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O ι : Type} [CommRing O] [IsLocalRing O] [Fintype ι] [DecidableEq ι]
  {M : Meas X} (hM : M.Laws) {L : Fld D} {t b : Bool} {Q : ι → Marked p}
include hM

theorem exists_level {y : BoundaryTwist D.B L.U X.Λ O} (h : (M.sys t b L).Through y Q) {Γ : LimitField p} (le : Γ ≤ D.Kc) (gal : IsGaloisExt Γ.toSubgroup L.U)
    (hR : D.pR ⊆ y.T.S) (sy : IsStable Γ y.T.S) (sQ : IsStable Γ (⋃ i, (Q i).w.prime L.U)) (dQ : ∀ i, (Q i).w.IsDeep D.K)
    (ch : ∀ g ∈ Γ, ∀ u ∈ L.U.toSubgroup, y.ch (g * u * g⁻¹) = y.ch u ∨ y.ch (g * u * g⁻¹) = y.ch u⁻¹) :
    ∃ T, Sym.Computes (M.sys t b L) T Q y ∧ IsLevel Γ T.S ∧ ∀ w ∈ T.S, w ∈ y.T.S ∨ w.IsDeep D.K := by
  obtain ⟨H, _, _, a, ⟨g, g1, g2⟩, un⟩ := SliceEulerFactors.exists_moving y
  obtain ⟨U, hU, rich⟩ := System.IsRichPrimeClass.of_subgroup y.T.level a.ker ⟨g, g.2, g1, by rwa [cl_of_mem g.2]⟩
  have V := (BoundaryExpansions.add y.T Q).level
  obtain ⟨A, aux, deep, onto⟩ := Aux.exists_onto h.base.odd h.base.complex (V.union hU.1) rich
  have lev : IsLevel Γ ((BoundaryExpansions.add y.T Q).S ∪ primesOf Γ A) :=
    .union ⟨⟨fun g m w => Or.imp (sy g m w) (sQ g m w), V.finite⟩, V.2⟩ (isPrimeSet_primesOf _ aux.primeSet.finite)
  have key : ∀ v ∈ primesOf Γ A, v.IsDeep D.K ∧ ∀ φ, v.IsFrob L.U φ → IsUnit (y.iwasawaTwist ((M.sys t b L).base.euler y.T.S v φ)) := by
    rintro v ⟨w, m, k⟩
    obtain ⟨q, m, pr, ov, one, ⟨u, hu, -, r⟩, -⟩ := aux.frob w m
    obtain ⟨g, hg, rfl⟩ := G.Fld.tr k (G.Fld.up (L := Γ) gal.le pr)
    have ne : a (cl _ _ q.φ) ≠ 1 := hu q ⟨ov, deep _ m⟩ one (aux.disjoint.notMem_of_mem_right m ∘ .inr) (ramKer_mono le_rfl Set.subset_union_right r)
    have n : g • q.w ∉ y.T.S := fun k => aux.avoid _ m g (.inl (.inl k))
    refine ⟨.conj ⟨ov.moving, fun _ k => (deep _ m).2 ⟨k.1, one k.1⟩⟩ (G.Fld.nm_of_mem_Kc₂ (le hg)), fun φ f => ?_⟩
    rw [h.base.normRel.euler_eq n (ov.isFrob.conj (G.Fld.nm gal hg)) (Place.mem_prime_self ..) f, SliceEulerFactors.iw_euler_eq_eval]
    rcases ch g hg _ ov.isFrob.1 with e | e <;> rw [e] <;> refine un _ ?_ _ (hM.cyclo (fun k => n (hR k)) t b L)
    exacts [ne, by rwa [cl_inv, map_inv, inv_ne_one]]
  obtain ⟨F, hF⟩ := onto.free Q h.base.deep (fun i => .inl (BoundaryExpansions.mem_add i)) h.base.inj (lev.mono gal.le).stable
    (fun w m => .inr ⟨w, m, Place.mem_prime_self ..⟩) fun i => .inl (BoundaryExpansions.mem_add i)
  refine ⟨⟨_, lev.mono gal.le⟩, ⟨fun _ m => .inl (.inl m), fun i => .inl (BoundaryExpansions.mem_add i), .of_hom F (Sum.forall.2 (forall_and.1 hF)),
    System.isUnit_eul _ _ fun v m => (key v (m.1.resolve_left m.2)).2⟩, lev, fun w m => m.elim (Or.imp_right fun m => ?_) fun m => .inr (key w m).1⟩
  obtain ⟨i, g, k, rfl⟩ := Set.mem_iUnion.1 m
  exact (dQ i).smul (L.le_K k)

theorem poly_conj {x : Pt X O} (gal : IsGaloisExt D.K.toSubgroup L.U) {g} (hg : g ∈ D.K) (h : (M.sys t false L).Through (x.tw.res L.le_K) Q)
    (h' : (M.sys t false L).Through (x.tw.res L.le_K) fun i => g • Q i) (u : IsUnit ((M.sys t false L).val (x.tw.res L.le_K)))
    (sQ : IsStable D.K (⋃ i, (Q i).w.prime L.U)) (dQ : ∀ i, (Q i).w.IsDeep D.K) (J) :
    (M.sys t false L).poly (x.tw.res L.le_K) (fun i => g • Q i) J = (M.sys t false L).poly (x.tw.res L.le_K) Q J := by
  obtain ⟨T, c, lev, -⟩ := exists_level hM h D.setting_le_conjugationFixedField gal x.T.ramifiedPlaces_subset_sliceModulus x.T.lv.level.stable sQ dQ fun g m u k => .inl (by
    rw [SliceEulerFactors.twistCharacter_res _ _ k, SliceEulerFactors.twistCharacter_res _ _ (gal.2 g m u k), SliceEulerFactors.twistCharacter_conj _ m])
  have i := inv_mem hg
  refine (c.transport h h' u (fun i => lev.stable g hg _ (c.mem i))
    (hM.conj t L _ i (gal.2 _ i) T (fun _ => (lev.stable.smul_mem_iff i).1) lev (x.T.R_subset.trans c.le)) (.inl rfl)
    (fun r => congrArg x.f ?_) (fun i => ?_) (fun i => ?_) J).trans (by rw [Int.cast_one, one_pow, one_mul])
  · refine (SliceEulerFactors.down_down ..).trans (.trans ?_ (SliceEulerFactors.down_down ..).symm)
    refine Lead.map_map _ _ _ (cl_all fun u m => ?_) r
    rw [Cl.conj_cl _ _ m]
    exact (Cl.map_cl _ _ (gal.2 _ i u m)).trans ((System.cl_conj i u).trans (Cl.map_cl _ _ m).symm)
  · rw [Cl.conj_cl _ _ (h'.base.deep i).isTau.1.2]; simp [mul_assoc]
  · rw [Cl.conj_cl _ _ (h'.base.deep i).isFrob.1]; simp [mul_assoc]

theorem poly_flip {S : LagrangianBundles.Lev D} {U : KuriharaLevel L.U} (k : (lv S).S ⊆ U.S) (j : _ →+* O) (hR : D.R ⊆ U.S) (hb : b = true → L = .K)
    (nm : ∀ g ∈ D.Kc, ∀ u ∈ L.U.toSubgroup, g * u * g⁻¹ ∈ L.U.toSubgroup)
    (fe : ∀ hL (T : KuriharaLevel L.U) (hT : ∀ w, D.c • w ∈ T.S → w ∈ T.S), G.DeepLevel D.toR D.K T.S →
      Associated (M.Θ t b L T) (Edge.map (Fam.isHom_conj_inv D.B D.c hL hT) (.id X.Λ) (M.Θ t b L T)))
    (h : (M.sys t b L).Through (tw L.le_K k j) Q) (u : IsUnit ((M.sys t b L).val (tw L.le_K k j)))
    (sQ : IsStable D.Kc (⋃ i, (Q i).w.prime L.U)) (dQ : ∀ i, (Q i).w.IsDeep D.K) (e : ι ↪ ι)
    (gen : ∀ (T : KuriharaLevel L.U) i, cl L.U.toSubgroup T.S (D.c * (Q (e i)).τ * D.c⁻¹) = cl _ T.S (Q i).τ⁻¹ ∧
      cl L.U.toSubgroup T.S (D.c * (Q (e i)).φ * D.c⁻¹) = cl _ T.S (Q i).φ) (J : Finset ι) :
    (M.sys t b L).poly (tw L.le_K k j) Q (J.map e) = (-1) ^ J.card * (M.sys t b L).poly (tw L.le_K k j) Q J := by
  obtain ⟨V, (k0 : _ ⊆ (V.lv.res L.le_K).S), (l : V.lv.res L.le_K ≤ U), dV⟩ := exists_deep_sliceModulus S k hR
  have n := h.base.notMem
  rw [← tw_raise L.le_K k0 j l] at h u ⊢
  replace h := Sym.through_of_raise h ((hM.normRel t b L hb).mono V.ramifiedPlaces_subset_sliceModulus) (hM.kuriharaRichHypotheses_base _ V.R_subset hb t)
  rw [SliceEulerFactors.poly_raise h l n u, SliceEulerFactors.poly_raise h l n u]
  rw [h.norm.val_raise] at u
  obtain ⟨T, c, lev, d⟩ := exists_level hM h le_rfl ⟨L.le_K.trans D.setting_le_conjugationFixedField, nm⟩ V.ramifiedPlaces_subset_sliceModulus (V.cStable.isStable V.lv.level.stable) sQ dQ fun g m u k => by
    rw [twistCharacter_eq_iwasawa_of _ _ _ k, twistCharacter_eq_iwasawa_of _ _ _ (inv_mem k), twistCharacter_eq_iwasawa_of _ _ _ (nm g m u k)]
    refine (D.mem_Kc.1 m).imp (fun m => by rw [tt_conj m]) fun m => ?_
    rw [tt_inv, ← tt_conj m u, ← tt_c (D.conj_mem_K (D.K_le_F m) (L.le_K k)), show D.c * (D.c⁻¹ * g * u * (D.c⁻¹ * g)⁻¹) * D.c⁻¹ = g * u * g⁻¹ by group]
  have := c.transport h (h.comp e) (isUnit_of_mul_isUnit_right u) (fun i => c.mem _)
    (fe (nm _ D.conjugation_mem_conjugationFixedField) T (fun _ => (lev.stable.smul_mem_iff D.conjugation_mem_conjugationFixedField).1)
      ⟨lev.mono D.setting_le_conjugationFixedField, V.R_subset.trans c.le, lev.stable _ D.conjugation_mem_conjugationFixedField, fun w m n => (d w m).elim (dV w · n) id⟩) (.inr rfl)
    (fun r => congrArg j (by rw [pr_down_eq_pr_trans, pr_down_eq_pr_trans, proj_map_conj_inv]))
    (fun i => inv_eq_iff_eq_inv.2 ((Cl.conj_cl _ _ (h.base.deep _).isTau.1.2).trans ((gen T i).1.trans (cl_inv ..))))
    (fun i => (congrArg Inv.inv ((Cl.conj_cl _ _ (h.base.deep _).isFrob.1).trans (gen T i).2)).trans (zpow_neg_one _).symm) J
  rwa [Int.cast_neg, Int.cast_one, Sys.poly, h.kuriharaNumber_comp] at this

theorem exists_aux (x : Pt X O) {V : KuriharaLevel D.K} (le : x.T.lv ≤ V) : ∃ A, Fine D A ∧ Aux.Onto D.K.toSubgroup ℤ_[p] V.S A ∧ (∀ w ∈ A, w ∉ V.S) ∧
    ∀ Z ⊆ A, ∀ t b, IsUnit ((M.sys t b .K).eul x.tw Z) := by
  obtain ⟨U, hU, rich⟩ := hM.rich_unit_eulerFactors x
  obtain ⟨A, aux, deep, onto⟩ := Aux.exists_onto D.p_ne_two D.K_complex (V.level.union hU.1) rich
  have n : ∀ v ∈ primesOf D.Kc A, v ∉ V.S := fun v ⟨w, m, g, _, e⟩ k => aux.avoid w m g (.inl (e ▸ k))
  have key : ∀ v ∈ primesOf D.Kc A, (D.Good v ∧ v.IsDeep D.K) ∧ ∀ t b, IsUnit ((M.sys t b .K).eul x.tw (v.prime D.Kc)) := by
    rintro v ⟨w, m, k⟩
    obtain ⟨q, m, pr, ov, one, ⟨u, hu, -, r⟩, -⟩ := aux.frob w m
    have k := G.Fld.tr k (G.Fld.up D.setting_le_conjugationFixedField pr)
    rw [Place.prime_eq_of_mem k, prime_eq_union_prime_conj]
    exact (hu q ⟨ov, deep _ m⟩ one (aux.disjoint.notMem_of_mem_right m ∘ .inr) (ramKer_mono le_rfl Set.subset_union_right r)).imp_left
      (good_prime · (deep _ m) k)
  refine ⟨_, ⟨isPrimeSet_primesOf _ aux.primeSet.finite, fun v m => (key v m).1⟩, (onto.anti V.level.stable Set.subset_union_left).mono
    fun w m => ⟨w, m, Place.mem_prime_self ..⟩, n, fun Z s t b => System.isUnit_eul _ _ fun v m φ f => ?_⟩
  have u := (key v (s m)).2 t b
  rw [prime_eq_union_prime_conj, Sys.eul, System.eul_union _ (Place.isPrimeSet_prime ..) (Place.isPrimeSet_prime ..)
    (System.disjoint_prime (Place.isPrimeSet_prime ..).stable (key v (s m)).1.1.c_notMem_prime),
    (hM.kuriharaRichHypotheses_base (L := .K) x.tw x.T.R_subset (fun _ => rfl) t).normRel.eul_prime (fun k => n v (s m) (le k)) f, RingHom.map_mul] at u
  exact isUnit_of_mul_isUnit_left u

end ArtinSoluble.L.SliceTheory.SliceFunctionalEquation
