import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace WeilDeligneTheory.F
instance (H : Subgroup G) : T2Space (Ab H) :=
  haveI : IsClosed ((commutator H).topologicalClosure : Set H) := Subgroup.isClosed_topologicalClosure _
  inferInstance
lemma cont_toAb (H : Subgroup G) : Continuous (toAb : H → Ab H) := QuotientGroup.continuous_mk
lemma ab_lift {H : Subgroup G} {A : Type} [CommGroup A] [TopologicalSpace A] [T2Space A] (χ : H →* A)
    (h : Continuous χ) : ∃ F : Ab H →* A, Continuous F ∧ ∀ g, F (toAb g) = χ g :=
  ⟨QuotientGroup.lift _ χ (Subgroup.topologicalClosure_minimal (t := χ.ker) _
    (Abelianization.commutator_subset_ker χ) (isClosed_singleton.preimage h)),
    continuous_quot_lift _ h, fun _ => rfl⟩
lemma exists_galoisAbelianization_conj {H H' : Subgroup G} (s : G) (h : ∀ g ∈ H, s * g * s⁻¹ ∈ H') : ∃ F : Ab H →* Ab H',
    Continuous F ∧ ∀ (g : H) (g' : H'), (g' : G) = s * g * s⁻¹ → F (toAb g) = toAb g' := by
  let c : H →* H' := MonoidHom.mk' (fun g => ⟨_, h g g.2⟩) fun a b => Subtype.ext (by simp [mul_assoc])
  obtain ⟨F, h0, hF⟩ := ab_lift ((QuotientGroup.mk' _).comp c : H →* Ab H')
    ((cont_toAb H').comp (Continuous.subtype_mk (by fun_prop) _))
  exact ⟨F, h0, fun g g' e => (hF g).trans (congrArg toAb (Subtype.ext e.symm))⟩
lemma mem_Gal_map {L : Fld} {s g : G} : g ∈ Gal (L.map (s⁻¹ : G).toAlgHom) ↔ s * g * s⁻¹ ∈ Gal L := by
  simp only [mem_Gal]
  exact ⟨fun h a ha => by
    have := congrArg s (h _ ⟨a, ha, rfl⟩)
    simpa using this, fun h _ ⟨a, ha, e⟩ => e ▸ by
    have := congrArg (s⁻¹ : G) (h a ha)
    simpa using this⟩
variable {x : Pt} {s : G} {hP' ho'}
lemma mem_D_smul (hs : s ∈ Gal x.k) {g : G} : g ∈ (mvP x (s • x.P) hP' ho').D ↔ s⁻¹ * g * s ∈ x.D :=
  and_congr mem_Dec_smul (show g ∈ Gal x.k ↔ s⁻¹ * g * s ∈ Gal x.k by
    rw [mul_mem_cancel_right hs, mul_mem_cancel_left (inv_mem hs)])
lemma pull_pt (hs : s ∈ Gal x.k) {y' : Pt} (h : (mvP x (s • x.P) hP' ho').IsLocalExtension y') : ∃ y, x.IsLocalExtension y ∧
    (∀ g, g ∈ y'.D ↔ s⁻¹ * g * s ∈ y.D) ∧ x.LocalNormGroup y = (mvP x (s • x.P) hP' ho').LocalNormGroup y' := by
  let τ := y'.k.equivMap (s⁻¹ : G).toAlgHom
  let y := ptP (y'.k.map (s⁻¹ : G).toAlgHom) τ.toLinearEquiv.finiteDimensional x.P x.max
  have hl : x.IsLocalExtension y := ⟨fun a ha => ⟨a, h.1 ha, mem_Gal.1 (inv_mem hs) a ha⟩, rfl⟩
  obtain ⟨F, hF⟩ := localNorm_conj hl s τ.symm.toRingEquiv (fun a => by
    obtain ⟨b, rfl⟩ := τ.surjective a
    exact (congrArg Subtype.val (τ.symm_apply_apply b)).trans (s.apply_symm_apply b).symm) h.2.symm h hs
  refine ⟨y, hl, fun g => and_congr (by rw [← h.2]; exact mem_Dec_smul)
    (Iff.trans (show g ∈ Gal y'.k ↔ _ by simp [mul_assoc]) mem_Gal_map.symm), Set.ext fun a => ⟨fun ⟨b, e⟩ =>
    ⟨Units.map F.toMonoidHom b, e.trans (hF b).symm⟩, fun ⟨b, e⟩ => ⟨Units.map F.symm.toMonoidHom b, ?_⟩⟩⟩
  rw [← hF]; simpa using e
lemma isPhi_conj {φ : x.Kˣ →* Ab x.D} (hp : IsPhiL x φ) (hs : s ∈ Gal x.k)
    {φ' : x.Kˣ →* Ab (mvP x (s • x.P) hP' ho').D} (key : ∀ a (g : x.D) (g' : (mvP x (s • x.P) hP' ho').D),
      (g : G) = s⁻¹ * g' * s → (φ' a = toAb g' ↔ φ a = toAb g)) : IsPhiL (mvP x (s • x.P) hP' ho') φ' := by
  have m1 : ∀ g ∈ x.D, s * g * s⁻¹ ∈ (mvP x (s • x.P) hP' ho').D := fun g hg =>
    (mem_D_smul hs).2 (by simpa [mul_assoc])
  refine ⟨fun π g' hπ e => ?_, fun y' hy' => ?_⟩
  · have := frob_iff.1 (hp.1 π ⟨_, (mem_D_smul hs).1 g'.2⟩ hπ ((key π _ g' rfl).1 e))
    have _i := hP'
    exact (frob_iff (k := x.k) (P := s • x.P)).2 ((isDeg_smul hs).2 this)
  obtain ⟨y, hy, e1, e2⟩ := pull_pt hs hy'.1
  have hy2 : x.Ab y := ⟨hy, fun a ha b hb => by
    have := (e1 _).1 (hy'.2 _ (m1 a ha) _ (m1 b hb))
    rwa [show s⁻¹ * (s * a * s⁻¹ * (s * b * s⁻¹) * (s * a * s⁻¹)⁻¹ * (s * b * s⁻¹)⁻¹) * s =
      a * b * a⁻¹ * b⁻¹ by group] at this⟩
  refine ⟨fun a g' e => ?_, fun g' => ?_⟩
  · rw [e1, ← e2]; exact (hp.2 y hy2).1 a ⟨_, (mem_D_smul hs).1 g'.2⟩ ((key a _ g' rfl).1 e)
  obtain ⟨a, g, e, hg⟩ := (hp.2 y hy2).2 ⟨_, (mem_D_smul hs).1 g'.2⟩
  refine ⟨a, ⟨_, m1 g g.2⟩, (key a g _ (by group)).2 e, (e1 _).2 ?_⟩
  change s⁻¹ * ((s * g * s⁻¹)⁻¹ * g') * s ∈ y.D
  rw [show s⁻¹ * ((s * g * s⁻¹)⁻¹ * g') * s = (g : G)⁻¹ * (s⁻¹ * g' * s) by group]; exact hg
lemma phi_conj (h : LocRec) (hs : s ∈ Gal x.k) (a : x.Kˣ) (g : x.D) (g' : (mvP x (s • x.P) hP' ho').D)
    (e : (g' : G) = s * g * s⁻¹) (ha : localArtinMap₂ x a = toAb g) : localArtinMap₂ (mvP x (s • x.P) hP' ho') a = toAb g' := by
  obtain ⟨F, -, hF⟩ := exists_galoisAbelianization_conj (H := x.D) (H' := (mvP x (s • x.P) hP' ho').D) s fun g hg =>
    (mem_D_smul hs).2 (by simpa [mul_assoc])
  obtain ⟨F', -, hF'⟩ := exists_galoisAbelianization_conj (H := (mvP x (s • x.P) hP' ho').D) (H' := x.D) s⁻¹ fun g hg => by
    simpa using (mem_D_smul hs).1 hg
  have := isPhi_conj (φ' := F.comp (localArtinMap₂ x)) (phi_spec h x) hs fun a g g' e =>
    ⟨fun e' => by
      obtain ⟨g₁, eg⟩ := toAb_surj (localArtinMap₂ x a)
      let g₂ : (mvP x (s • x.P) hP' ho').D := ⟨s * g₁ * s⁻¹, (mem_D_smul hs).2 (by simp [mul_assoc])⟩
      rw [MonoidHom.comp_apply, eg, hF g₁ g₂ rfl] at e'
      rw [← hF' g' g (by rw [e, inv_inv]), ← e', eg, hF' g₂ g₁ (by simp [g₂, mul_assoc])],
    fun e' => (congrArg F e').trans (hF _ _ (by rw [e]; group))⟩
  rw [(h _).unique (phi_spec h _) this]
  exact (congrArg F ha).trans (hF _ _ e)
lemma rec_conj (h : CFT) (x : Pt) (P' hP' ho') (w : x.W) (w' : WW x.k P') (s) (hs : s ∈ Gal x.k)
    (eP : P' = s • x.P) (e : (w' : G) = s * w * s⁻¹) : weilReciprocityMap (mvP x P' hP' ho') w' = weilReciprocityMap x w := by
  subst eP
  refine phi_inj h.le (phi_spec h.lr _) ((localArtinMap_weilReciprocityMap h (mvP x _ hP' ho') w').trans
    (phi_conj h.lr hs _ _ _ ?_ (localArtinMap_weilReciprocityMap h x w)).symm)
  change (w' : G)⁻¹ = s * (w : G)⁻¹ * s⁻¹
  rw [e]; group
lemma cont_of_ker {A B : Type} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalGroup A] [IsTopologicalGroup B] (χ : A →* B) {s : Set A} (hs : s ∈ 𝓝 1)
    (h : ∀ a ∈ s, χ a = 1) : Continuous χ :=
  continuous_of_continuousAt_one χ ((continuousAt_congr (g := fun _ => 1) (mem_of_superset hs h)).2
    continuousAt_const)
lemma exists_principalUnits_le_ker (χ : x.Kˣ →* ℂˣ) (h : Continuous χ) : ∃ n, ∀ a ∈ PrincipalUnits₅ x.v n, χ a = 1 := by
  obtain ⟨n, hn⟩ := exists_principalUnits_subset (((Units.continuous_val.comp h).tendsto' 1 1 (by simp))
    (Metric.ball_mem_nhds (1 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)))
  exact ⟨n, fun a ha => Units.ext (no_small fun k => by simpa [dist_eq_norm] using hn (pow_mem ha k))⟩
lemma comm_mod {Γ : Type} [Group Γ] {M : Subgroup Γ} [M.Normal] {a b u v : Γ} (h1 : u⁻¹ * a ∈ M)
    (h2 : v⁻¹ * b ∈ M) : (u * v * u⁻¹ * v⁻¹)⁻¹ * (a * b * a⁻¹ * b⁻¹) ∈ M := by
  rw [← QuotientGroup.eq] at h1 h2 ⊢
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, h1, h2]
lemma ab_of_char {φ} (hp : IsPhiL x φ) {A : Type} [CommGroup A] (l : x.W →* A) (N : Fld)
    [FiniteDimensional ℚ N] (hl : ∀ g : x.W, (g : G) ∈ LocalInertiaGroup x.k x.P → (g : G) ∈ Gal N → l g = 1) :
    ∃ y, x.Ab y ∧ ∀ w : x.W, (w : G) ∈ y.D → (w : G) ∈ LocalInertiaGroup x.k x.P → l w = 1 := by
  obtain ⟨M, hM, le, nm⟩ := exists_normal N
  have : (Gal M).Normal := ⟨fun x hx g => nm g x hx⟩
  obtain ⟨H, hH⟩ : ∃ H : Subgroup G, ∀ g, g ∈ H ↔ (∃ u : x.W, l u = 1 ∧ u = g) ∧ g ∈ LocalInertiaGroup x.k x.P :=
    ⟨l.ker.map x.W.subtype ⊓ LocalInertiaGroup x.k x.P, fun _ => Iff.rfl⟩
  obtain ⟨y, hy, e⟩ := exists_pt x (V := (H ⊔ Gal M) ⊓ x.D) (N := M) inf_le_right
    (le_inf (inf_le_right.trans le_sup_right) inf_le_left)
  refine ⟨y, ⟨hy, fun a ha b hb => ?_⟩, fun w a1 a2 => ?_⟩
  · rw [e]
    refine Subgroup.mem_inf.2 ⟨?_, (ab_self x).2 a ha b hb⟩
    obtain ⟨u, hu, h1⟩ := exists_mem_weilGroup_inv_mul_mem_gal M ha
    obtain ⟨v, hv, h2⟩ := exists_mem_weilGroup_inv_mul_mem_gal M hb
    refine Subgroup.mem_sup_of_normal_right.2 ⟨u * v * u⁻¹ * v⁻¹, (hH _).2
      ⟨⟨⟨u, hu⟩ * ⟨v, hv⟩ * ⟨u, hu⟩⁻¹ * ⟨v, hv⟩⁻¹, ?_, by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]⟩, ?_⟩, _, comm_mod h1 h2, mul_inv_cancel_left _ _⟩
    · rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (l _) (l ⟨v, hv⟩)]; group
    · simpa using inv_mul_mem_localInertiaGroup_of_toAb_eq hp (toAb_one.trans (toAb_comm ⟨u, weilGroup_le_loc hu⟩ ⟨v, weilGroup_le_loc hv⟩).symm)
  rw [e] at a1
  obtain ⟨u', hu', n, hn, en⟩ := Subgroup.mem_sup_of_normal_right.1 (Subgroup.mem_inf.1 a1).1
  obtain ⟨⟨u, hu, rfl⟩, hI⟩ := (hH _).1 hu'
  have a3 : ((u⁻¹ * w : x.W) : G) = n := by simp [← en]
  have := hl (u⁻¹ * w) (mul_mem (inv_mem hI) a2) (a3 ▸ Gal_anti le hn)
  rwa [map_mul, map_inv, hu, inv_one, one_mul] at this
lemma fac_rec (h : CFT) {A : Type} [CommGroup A] (l : x.W →* A) (N : Fld) [FiniteDimensional ℚ N]
    (hl : ∀ g : x.W, (g : G) ∈ LocalInertiaGroup x.k x.P → (g : G) ∈ Gal N → l g = 1) :
    ∃ χ : x.Kˣ →* A, (∃ s ∈ 𝓝 (1 : x.Kˣ), ∀ a ∈ s, χ a = 1) ∧ ∀ w, χ (weilReciprocityMap x w) = l w := by
  have hp := phi_spec h.lr x
  obtain ⟨y, hy2, hk⟩ := ab_of_char hp l N hl
  have k1 : ∀ w : x.W, weilReciprocityMap x w ∈ x.LocalNormGroup y → weilReciprocityMap x w ∈ CompletionUnits x.v → l w = 1 := fun w h1 h2 =>
    hk w (inv_mem_iff.1 (((hp.2 y hy2).1 _ _ (localArtinMap_weilReciprocityMap h x w)).2 h1))
      ((deg_eq_zero w.2).1 (neg_eq_zero.1 ((ord_weilReciprocityMap h x w).symm.trans h2)))
  obtain ⟨U, eU, oU⟩ := exists_isOpen_normGroup h.le hy2
  let χ := (weilReciprocityMap x).liftOfSurjective (rec_surj h x) ⟨l, fun w hw => k1 w (by
    rw [← eU, show weilReciprocityMap x w = 1 from hw]; exact U.one_mem) (by rw [show weilReciprocityMap x w = 1 from hw]; exact one_mem _)⟩
  have hχ : ∀ w, χ (weilReciprocityMap x w) = l w := MonoidHom.liftOfRightInverse_comp_apply _ _ _ _
  refine ⟨χ, ⟨_, (oU.inter (isOpen_completionUnits x.v)).mem_nhds ⟨U.one_mem, one_mem (CompletionUnits x.v)⟩, fun a ha => ?_⟩, hχ⟩
  obtain ⟨w, rfl⟩ := rec_surj h x a
  rw [hχ]; exact k1 w (eU ▸ ha.1) ha.2
lemma rec_small (h : CFT) {V : Subgroup x.Kˣ} (hV : IsOpen (V : Set x.Kˣ)) : ∃ N : Fld,
    FiniteDimensional ℚ N ∧ ∀ g : x.W, (g : G) ∈ LocalInertiaGroup x.k x.P → (g : G) ∈ Gal N → weilReciprocityMap x g ∈ V := by
  obtain ⟨y, hy, H⟩ := cut h.le (phi_spec h.lr x) hV
  exact ⟨y.k, y.fd, fun g h1 h2 => H _ _ (localArtinMap_weilReciprocityMap h x g)
    (inv_mem ((ab_D hy.1).ge ⟨localInertiaGroup_le_loc h1, h2⟩)) (inv_mem h1)⟩
lemma ch1 (h : CFT) (x : Pt) (θ) : IsCh x.k x.P 1 θ ↔ ∃ χ : x.Kˣ →* ℂˣ, Continuous χ ∧ θ = chQ x χ := by
  constructor
  · rintro ⟨ρ, ⟨N, hN, hs⟩, rfl⟩
    obtain ⟨χ, ⟨s, h1, h2⟩, h3⟩ := fac_rec h (Matrix.detMonoidHom.comp ρ).toHomUnits N fun g a b =>
      Units.ext (by simp [hs g a b])
    refine ⟨χ, cont_of_ker χ h1 h2, ?_⟩
    unfold ch chQ; congr 1; funext w
    simp [h3, Matrix.trace_fin_one]
  · rintro ⟨χ, hχ, rfl⟩
    obtain ⟨n, hn⟩ := exists_principalUnits_le_ker χ hχ
    obtain ⟨N, hN, H⟩ := rec_small h (isOpen_principalUnits₃ x.v n)
    refine ⟨(algebraMap ℂ (Mat 1 ℂ)).toMonoidHom.comp ((Units.coeHom ℂ).comp (χ.comp (weilReciprocityMap x))),
      ⟨N, hN, fun g a b => by simp [hn _ (H g a b)]⟩, ?_⟩
    unfold ch chQ; congr 1; funext w
    simp [Matrix.trace_fin_one, Matrix.algebraMap_matrix_apply]
end WeilDeligneTheory.F
namespace WeilDeligneTheory
theorem rec' (h : CFT) (_hW : T.Weil) : T.Rec where
  ext := F.ext
  spec := F.rec_spec h
  surj := F.rec_surj h
  val := F.rec_val h
  norm := F.rec_norm h
  conj := F.rec_conj h
  ch1 := F.ch1 h
end WeilDeligneTheory
