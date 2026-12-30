import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.TaylorCoefficients.MultiplicationIterates

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.UltrametricPolydiscs
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G} {D : FormalLogarithmData S}

theorem mvPowerSeries_map_injective_of_injective {A B σ : Type} [CommRing A] [CommRing B] {ψ : A →+* B}
    (h : Function.Injective ψ) : Function.Injective (MvPowerSeries.map (σ := σ) ψ) := by
  intro f g e
  ext I
  apply h
  rw [← coeff_map, ← coeff_map, e]

theorem exists_ringHom_lift_of_coeff_mem_range {A B σ : Type} [CommRing A] [CommRing B] {ψ : A →+* B}
    (h : Function.Injective ψ) (T : A →+* MvPowerSeries σ B)
    (hT : ∀ (x : A) (I : σ →₀ ℕ), ∃ y : A, ψ y = coeff I (T x)) :
    ∃ t : A →+* MvPowerSeries σ A, ∀ x : A, MvPowerSeries.map ψ (t x) = T x := by
  choose t0 ht using hT
  obtain ⟨t, e⟩ : ∃ t : A → MvPowerSeries σ A, ∀ x : A, MvPowerSeries.map ψ (t x) = T x :=
    ⟨t0, fun x => MvPowerSeries.ext fun I => (coeff_map _ _ _).trans (ht x I)⟩
  have hi := mvPowerSeries_map_injective_of_injective (σ := σ) h
  exact ⟨{ toFun := t
           map_one' := hi (by rw [e, map_one, map_one])
           map_mul' := fun x y => hi (by rw [e, map_mul, map_mul, e, e])
           map_zero' := hi (by rw [e, map_zero, map_zero])
           map_add' := fun x y => hi (by rw [e, map_add, map_add, e, e]) }, e⟩

theorem map_subst_map_eq_subst_map {A B R K σ : Type} [CommRing A] [CommRing B] [CommRing R] [CommRing K] [Finite σ]
    (s : B →+* R) (ι : A →+* B) (s' : A →+* R) (cB : K →+* B) (al : K →+* R)
    (h1 : ∀ a : A, s (ι a) = s' a) (h2 : ∀ a : K, s (cB a) = al a) (P : σ → MvPowerSeries σ K)
    (hP : ∀ i : σ, constantCoeff (P i) = 0) (f : MvPowerSeries σ A) :
    MvPowerSeries.map s (subst (fun i : σ => MvPowerSeries.map cB (P i)) (MvPowerSeries.map ι f)) =
      subst (fun i : σ => MvPowerSeries.map al (P i)) (MvPowerSeries.map s' f) := by
  have ha : HasSubst (fun i : σ => MvPowerSeries.map cB (P i)) :=
    hasSubst_of_constantCoeff_zero fun i => by rw [constantCoeff_map, hP, map_zero]
  rw [map_subst ha]
  congr 1
  · funext i
    ext I
    rw [coeff_map, coeff_map, coeff_map, h2]
  · ext I
    rw [coeff_map, coeff_map, coeff_map, h1]

theorem algebraMap_ainf_eq_mono_zero (c : Cp) : algebraMap Cp S.Ainf c = S.mono 0 (C c) := by
  rw [← monoZeroRingHom_C, monoZeroRingHom_apply]

theorem exists_ringHom_eq_levelRestriction (D : FormalLogarithmData S) (n : ℕ) : ∃ ψ : S.A n ⊤ →+* S.PS, ∀ x : S.A n ⊤, ψ x = D.k n x :=
  ⟨(logRestrictionRingHom D n).comp (S.A n ⊤).subtype, fun x => by
    rw [RingHom.comp_apply, Subring.subtype_apply, restriction_eq_logRestrictionRingHom]⟩

theorem injective_of_eq_levelRestriction (hd : DiscAll S) (hk : D.RestrictionMapIdentities₂) {n : ℕ}
    (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) {ψ : S.A n ⊤ →+* S.PS}
    (hψ : ∀ x : S.A n ⊤, ψ x = D.k n x) : Function.Injective ψ := fun x y e =>
  Subtype.ext (as_eq_of_k hk hd hT x.2 y.2 (by rw [← hψ, ← hψ, e]))

theorem exists_levelTaylorMap (hC : CurveStatement) (hd : DiscAll S) (hk : D.RestrictionMapIdentities₂) (hDe : D.PDe) {n : ℕ}
    (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)))
    (h : ∀ (x : S.A n ⊤) (I : Fin S.g →₀ ℕ), ∃ y : S.A n ⊤, D.k n y = D.TranslateCoefficient I (D.k n x)) :
    ∃ t : S.A n ⊤ →+* MvPowerSeries (Fin S.g) (S.A n ⊤), ∀ (x : S.A n ⊤) (I : Fin S.g →₀ ℕ),
      D.k n (coeff I (t x) : S.A n ⊤) = D.TranslateCoefficient I (D.k n x) := by
  have hFl : HasSubst D.FormalGroupLawOfLog := hasSubst_of_constantCoeff_zero fun i => (hDe.1 i).2
  obtain ⟨c, hc⟩ := (hC Cp (Fin S.g) (Fin S.g)).1
  obtain ⟨ψ, hψ⟩ := exists_ringHom_eq_levelRestriction D n
  obtain ⟨T, hTa⟩ : ∃ T : S.A n ⊤ →+* MvPowerSeries (Fin S.g) S.PS,
      ∀ (x : S.A n ⊤) (I : Fin S.g →₀ ℕ), coeff I (T x) = D.TranslateCoefficient I (D.k n x) :=
    ⟨(c.comp (substAlgHom hFl).toRingHom).comp ψ, fun x I => by
      rw [RingHom.comp_apply, RingHom.comp_apply, hψ, hc, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        coe_substAlgHom, FormalLogarithmData.TranslateCoefficient]⟩
  obtain ⟨t, ht⟩ := exists_ringHom_lift_of_coeff_mem_range (injective_of_eq_levelRestriction hd hk hT hψ) T fun x I => by
    obtain ⟨y, e⟩ := h x I
    exact ⟨y, by rw [hψ, hTa, e]⟩
  exact ⟨t, fun x I => by rw [← hψ, ← coeff_map, ht, hTa]⟩

theorem exists_ringHom_A_subtype_eq_algebraMap (n : ℕ) :
    ∃ cB : Cp →+* S.A n ⊤, ∀ a : Cp, (S.A n ⊤).subtype (cB a) = algebraMap Cp S.Ainf a :=
  ⟨(algebraMap Cp S.Ainf).codRestrict (S.A n ⊤) fun a => by
    rw [algebraMap_ainf_eq_mono_zero]; exact monoC_mem S n a, fun _ => rfl⟩

theorem exists_subring_inclusion_hom {R : Type} [CommRing R] {A B : Subring R} (h : A ≤ B) :
    ∃ ι : A →+* B, ∀ a : A, B.subtype (ι a) = A.subtype a :=
  ⟨Subring.inclusion h, fun _ => rfl⟩

theorem exists_ringHom_A_inclusion_of_le {m n : ℕ} (hmn : m ≤ n) : ∃ ι : S.A m ⊤ →+* S.A n ⊤,
    ∀ a : S.A m ⊤, (S.A n ⊤).subtype (ι a) = (S.A m ⊤).subtype a :=
  exists_subring_inclusion_hom (S.A_mono hmn ⊤)

theorem map_eq_subst_map_of_compatible {A B R K Q σ : Type} [CommRing A] [CommRing B] [CommRing R] [CommRing K] [CommRing Q]
    [Finite σ] (s : B →+* R) (ι : A →+* B) (s' : A →+* R) (cB : K →+* B) (al : K →+* R)
    (h1 : ∀ a : A, s (ι a) = s' a) (h2 : ∀ a : K, s (cB a) = al a) (P : σ → MvPowerSeries σ K)
    (hP : ∀ i : σ, constantCoeff (P i) = 0) (ψ : B →+* Q) (hψ : Function.Injective ψ)
    (cQ : K →+* Q) (h3 : ∀ a : K, ψ (cB a) = cQ a) (u : MvPowerSeries σ A) (v : MvPowerSeries σ B)
    (w : (σ →₀ ℕ) → Q) (hw : ∀ I : σ →₀ ℕ, ψ (ι (coeff I u)) = w I)
    (hv : ∀ I : σ →₀ ℕ, ψ (coeff I v) =
      coeff I (subst (fun i : σ => MvPowerSeries.map cQ (P i)) (w : MvPowerSeries σ Q))) :
    MvPowerSeries.map s v =
      subst (fun i : σ => MvPowerSeries.map al (P i)) (MvPowerSeries.map s' u) := by
  have key : v = subst (fun i : σ => MvPowerSeries.map cB (P i)) (MvPowerSeries.map ι u) := by
    apply mvPowerSeries_map_injective_of_injective hψ
    rw [map_subst_map_eq_subst_map ψ ι (ψ.comp ι) cB cQ (fun _ => rfl) h3 P hP]
    have e : MvPowerSeries.map (ψ.comp ι) u = (w : MvPowerSeries σ Q) :=
      MvPowerSeries.ext fun I => (coeff_map _ _ _).trans (hw I)
    rw [e]
    exact MvPowerSeries.ext fun I => (coeff_map _ _ _).trans (hv I)
  rw [key]
  exact map_subst_map_eq_subst_map s ι s' cB al h1 h2 P hP u

theorem auxiliary_key_relation (hC : CurveStatement) (hd : DiscAll S) (hk : D.RestrictionMapIdentities₂) (hDe : D.PDe) {m n : ℕ} (hmn : m ≤ n)
    (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) (x : S.Ainf)
    (u : MvPowerSeries (Fin S.g) (S.A m ⊤)) (v : MvPowerSeries (Fin S.g) (S.A n ⊤))
    (hu : ∀ I : Fin S.g →₀ ℕ, D.k m (coeff I u : S.A m ⊤) = D.TranslateCoefficient I (D.k m x))
    (hv : ∀ I : Fin S.g →₀ ℕ, D.k n (coeff I v : S.A n ⊤) = D.TranslateCoefficient I (D.k n x)) :
    MvPowerSeries.map (S.A n ⊤).subtype v =
      subst (fun i : Fin S.g => MvPowerSeries.map (algebraMap Cp S.Ainf) (S.powerSeriesFamilyIterate D.pp (n - m) i))
        (MvPowerSeries.map (S.A m ⊤).subtype u) := by
  obtain ⟨cB, hcB⟩ := exists_ringHom_A_subtype_eq_algebraMap (S := S) n
  obtain ⟨ι, hι⟩ := exists_ringHom_A_inclusion_of_le (S := S) hmn
  obtain ⟨ψ, hψ⟩ := exists_ringHom_eq_levelRestriction D n
  refine map_eq_subst_map_of_compatible _ ι _ cB _ hι hcB _ (constantCoeff_iterate_mulByPrime D (n - m)) ψ (injective_of_eq_levelRestriction hd hk hT hψ) C (fun a => ?_)
    u v (fun I => subst (S.powerSeriesFamilyIterate D.pp (n - m)) (D.TranslateCoefficient I (D.k m x))) (fun I => ?_) (fun I => ?_)
  · rw [hψ, ← Subring.subtype_apply, hcB, algebraMap_ainf_eq_mono_zero, (hk n).2.2.1]
  · rw [hψ, ← Subring.subtype_apply, hι, Subring.subtype_apply, k_iter D hmn, hu]
  · rw [hψ, hv, FormalLogarithmData.TranslateCoefficient, k_iter D hmn, currySeries_subst_powerSeriesFamilyIterate hC hDe]

theorem formalLogarithmData_levelTaylor_property (hC : CurveStatement) (hd : DiscAll S) (hk : D.RestrictionMapIdentities₂) (hDe : D.PDe) (htb : D.Ptb) :
    D.TaylorMapProperty := by
  intro n0 rk hT0 hrk hK
  have hT : ∀ n, n0 ≤ n → S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) := fun n hn =>
    hT0.trans (fun a ha => S.lat_mono hn ha)
  choose t hkt using fun (n : ℕ) (hn : n0 ≤ n) => exists_levelTaylorMap hC hd hk hDe (hT n hn) fun x I => by
    obtain ⟨y, hy, e, -⟩ := htb n (rk n) (hT n hn) (hrk n).1 (hrk n).2 (hK n hn) x x.2 I
    exact ⟨⟨y, hy⟩, e⟩
  have hco : ∀ n (hn : n0 ≤ n) (x : S.A n ⊤) (I : Fin S.g →₀ ℕ),
      coeff I (((MvPowerSeries.map (S.A n ⊤).subtype).comp (t n hn)) x) =
        ((coeff I (t n hn x) : S.A n ⊤) : S.Ainf) := fun n hn x I => by
    rw [RingHom.comp_apply, coeff_map, Subring.subtype_apply]
  refine ⟨fun n hn => (MvPowerSeries.map (S.A n ⊤).subtype).comp (t n hn),
    fun n hn x I => ?_, fun n hn x => ?_, fun n hn x I => ?_,
    fun n hn x I => ?_, fun m n hm hn hmn x => ?_⟩
  · rw [hco]
    exact (coeff I (t n hn x)).2
  · rw [← coeff_zero_eq_constantCoeff_apply, hco]
    exact as_eq_of_k hk hd (hT n hn) (coeff 0 (t n hn x)).2 x.2
      ((hkt n hn x 0).trans (hDe.2.2.2.1 _))
  · obtain ⟨y, hy, e, hb⟩ := htb n (rk n) (hT n hn) (hrk n).1 (hrk n).2 (hK n hn) x x.2 I
    have : ((coeff I (t n hn x) : S.A n ⊤) : S.Ainf) = y :=
      as_eq_of_k hk hd (hT n hn) (coeff I (t n hn x)).2 hy ((hkt n hn x I).trans e.symm)
    rw [hco, this]
    exact hb
  · rw [hco, hkt]
  · rw [RingHom.comp_apply, RingHom.comp_apply]
    exact auxiliary_key_relation hC hd hk hDe hmn (hT n hn) x _ _ (hkt m hm x) (hkt n hn ⟨x, S.A_mono hmn ⊤ x.2⟩)

theorem curveLevelTaylorProperty_holds (p : ℕ) [Fact p.Prime] : CurveLevelTaylorProperty p :=
  fun hC _ _ _ _ hd _ hk hDe htb => formalLogarithmData_levelTaylor_property hC hd hk hDe htb

end

end AbsoluteGrothendieck.TiltCurvesLeaf
