import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.ClopenClassStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Pointwise
theorem pj_up_castSucc {p : ℕ} [Fact p.Prime] {g n r : ℕ} {X : HyperbolicMarkedExtension p g n} {Y : HyperbolicMarkedExtension p g (n + r)} (t : MovingCuspTower X r Y) (U : Up Y) (i : Fin (r + 1)) :
    (t.up U).pj i.castSucc = (t.pj i).comp U.A.N.π := by
  simp [MovingCuspTower.pj]
theorem pj_up_last {p : ℕ} [Fact p.Prime] {g n r : ℕ} {X : HyperbolicMarkedExtension p g n} {Y : HyperbolicMarkedExtension p g (n + r)} (t : MovingCuspTower X r Y) (U : Up Y) :
    (t.up U).pj (Fin.last _) = (t.pj (Fin.last _)).comp U.A.f := by
  simp [MovingCuspTower.pj]
theorem EXT_of_XP_of_XF (xp : MovingCuspExists) (xf : MovingCuspIsFrame) : FrameExtendsToAllLevels := by
  intro p _ g n X D h
  have k : ∀ r Y (t : MovingCuspTower X r Y), Y.Fr (D.comap (t.pj 0).toMonoidHom) := by
    intro r Y t
    induction t with
    | base => exact h
    | up t U ih =>
      have e := pj_up_castSucc t U 0
      rw [Fin.castSucc_zero] at e
      rw [e]
      exact xf p g _ _ _ U ih
  exact ⟨fun r Y t => xp p g _ Y _ (k r Y t), k⟩
theorem SE_holds : CompactFamilyClassesSeparated := by
  intro Z X _ _ _ _ _ _ R τ A B hτ hR hA hB h
  have cl : ∀ C : Set X, IsClosed C → IsClosed {t | ∃ s ∈ C, R s t} := fun C hC => by
    have : {t | ∃ s ∈ C, R s t} = τ '' (Set.univ ×ˢ C) := by
      ext t; constructor
      · rintro ⟨s, a, b⟩; obtain ⟨z, rfl⟩ := (hR _ _).1 b; exact ⟨(z, s), ⟨trivial, a⟩, rfl⟩
      · rintro ⟨⟨z, s⟩, a, rfl⟩; exact ⟨s, a.2, (hR _ _).2 ⟨z, rfl⟩⟩
    rw [this]; exact ((isCompact_univ.prod hC.isCompact).image hτ).isClosed
  obtain ⟨C, c1, c2, c3⟩ := exists_clopen_of_closed_subset_open hA (cl B hB).isOpen_compl (by
    rintro s hs ⟨t, a, b⟩; exact h s hs t a (R.symm b))
  refine ⟨{t | ∃ s ∈ C, R s t}, ⟨⟨cl C c1.1, ?_⟩, ?_⟩, fun s hs => ⟨s, c2 hs, R.refl _⟩, Set.disjoint_left.2 ?_⟩
  · have : {t | ∃ s ∈ C, R s t} = ⋃ z, (fun t => τ (z, t)) ⁻¹' C := by
      ext t; simp only [Set.mem_iUnion]; constructor
      · rintro ⟨s, a, b⟩; obtain ⟨z, rfl⟩ := (hR _ _).1 (R.symm b); exact ⟨z, a⟩
      · rintro ⟨z, a⟩; exact ⟨_, a, R.symm ((hR _ _).2 ⟨z, rfl⟩)⟩
    rw [this]; exact isOpen_iUnion fun z => c1.2.preimage (by fun_prop)
  · rintro s t a ⟨u, b, c⟩; exact ⟨u, b, R.trans c a⟩
  · rintro t ht ⟨s, a, b⟩; exact c3 a ⟨t, ht, R.symm b⟩
theorem IZ_of_SP (sp : CompactActionBlocks) : IZ := by
  intro p _ G X _ _ _ _ R W k T m io add ind inv φ hφ sup
  classical
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨G₀, -, va⟩ := io.1
  let H : Subgroup G := ⨅ c, MulAction.stabilizer G (φ ⁻¹' {c})
  have hH : H.index ≠ 0 := Subgroup.index_iInf_ne_zero fun c => (va _ (φ.isLocallyConstant.isClopen_fiber c)).1
  have fx : ∀ x ∈ H, ∀ t, φ (x • t) = φ t := fun x hx t => by
    have h : x • φ ⁻¹' {φ t} = φ ⁻¹' {φ t} := Subgroup.mem_iInf.1 hx (φ t)
    have : x • t ∈ φ ⁻¹' {φ t} := h ▸ Set.smul_mem_smul_set rfl
    exact this
  obtain ⟨n, C, x, h1, h2⟩ := sp p G X R W H k io hH
  have sa : ∀ i l, IsClopenSaturated R ((x i l).1 • C i) := fun i l => by
    have e : (x i l).1 • C i = (fun t => (x i l).1⁻¹ • t) ⁻¹' C i := by ext t; exact Set.mem_smul_set_iff_inv_smul_mem
    rw [e]; exact ⟨(h1 i).1.1.preimage (io.2.1 _), fun s t a b => (h1 i).1.2 _ _ (io.2.2.1 _ _ _ a) b⟩
  let μ : T →+ ZMod (p ^ k) := AddMonoidHom.mk' (fun a => m a) fun a b => add _ a.2 _ b.2
  have e : (⟨φ, hφ⟩ : T) = ∑ z : Fin n × Fin (p ^ k), ⟨φ.indicator (sa z.1 z.2).1, ind φ hφ _ (sa _ _)⟩ := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    ext t
    have := map_sum (LocallyConstant.evalAddMonoidHom (Y := ZMod (p ^ k)) t) (fun z : Fin n × Fin (p ^ k) => φ.indicator (sa z.1 z.2).1) Finset.univ
    refine Eq.trans ?_ this.symm
    change φ t = ∑ z : Fin n × Fin (p ^ k), φ.indicator (sa z.1 z.2).1 t
    by_cases ht : t ∈ W
    · obtain ⟨z, a, b⟩ := h2 t ht
      rw [Finset.sum_eq_single z (fun y _ c => LocallyConstant.indicator_of_notMem _ _ fun d => c (b y d)) (by simp), LocallyConstant.indicator_of_mem _ _ a]
    · rw [sup t ht, Finset.sum_eq_zero fun y _ => LocallyConstant.indicator_of_notMem _ _ fun d => ht ((h1 _).2.2 _ d)]
  change μ ⟨φ, hφ⟩ = 0
  rw [e, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_congr rfl fun l _ => show μ _ = m (φ.indicator (h1 i).1.1) from inv _ (ind φ hφ _ (sa i l)) _ (ind φ hφ _ (h1 i).1) (x i l).1 fun t => by
    by_cases ht : t ∈ C i
    · rw [LocallyConstant.indicator_of_mem _ _ ht, LocallyConstant.indicator_of_mem _ _ (Set.smul_mem_smul_set ht), fx _ (x i l).2]
    · rw [LocallyConstant.indicator_of_notMem _ _ ht, LocallyConstant.indicator_of_notMem _ _ fun d => ht (Set.smul_mem_smul_set_iff.1 d)]]
  simp
theorem X3_of (uf : MovingCuspBasicProperties) (n0 : N0) (n2 : N2) (n3 : N3) (xp : MovingCuspExists) (xf : MovingCuspIsFrame) : X3 := by
  intro p _ g X hi hU r Y t
  have k : ∀ U : Up X, U.fo.Fr (X.M.π.comp U.A.N.π).toMonoidHom.ker := fun U => by
    obtain ⟨x, hx⟩ := hi
    obtain ⟨e, rfl⟩ := X.M.surj x
    obtain ⟨Z, hZ⟩ := (uf p g 0 X U).2.2.2.2.1
    refine ⟨⟨e, hx⟩, ⟨inferInstance, isClosed_singleton.preimage (X.M.π.comp U.A.N.π).continuous, fun q => ?_, fun d hd => ?_⟩,
      ⟨Z, fun z hz => hZ ▸ subset_closure (Subgroup.subset_closure hz), fun z hz => ?_⟩, fun q H h1 h2 => ?_⟩
    · change X.M.π (U.A.N.π (U.A.N.j q)) = 1
      rw [Mx_proj_comp_j, map_one]
    · change X.χ (X.M.π (U.A.N.π d)) = 1
      rw [show X.M.π (U.A.N.π d) = 1 from hd, map_one]
    · exact closure_mono (SetLike.coe_subset_coe.2 le_sup_left) (hZ.le hz)
    have bg : ∀ y, U.CentralizerMovesPointFiniteIndex (y * q * y⁻¹) := fun y => by
      refine ⟨(H.map U.A.N.π.toMonoidHom).comap X.M.j.toMonoidHom, ?_, ?_⟩
      · rw [Subgroup.index_comap]
        have e : X.M.j.toMonoidHom.range = ((X.M.π.comp U.A.N.π).toMonoidHom.ker).map U.A.N.π.toMonoidHom := by
          ext z; constructor
          · rintro ⟨w, rfl⟩
            obtain ⟨u, hu⟩ := U.A.N.surj (X.M.j w)
            exact ⟨u, show X.M.π (U.A.N.π u) = 1 by rw [hu, Mx_proj_comp_j], hu⟩
          · rintro ⟨u, a, rfl⟩; exact (X.M.ex _).1 a
        rw [e, ← Subgroup.relIndex_comap]
        exact fun c => h1 (Subgroup.relIndex_eq_zero_of_le_left (Subgroup.le_comap_map _ _) c)
      · rintro w ⟨d, a, b⟩
        obtain ⟨u, hu⟩ := h2 d a
        have hu : d * U.A.N.j q * d⁻¹ = U.A.N.j u * U.A.N.j q * (U.A.N.j u)⁻¹ := hu ()
        refine ⟨U.A.N.j y * ((U.A.N.j u)⁻¹ * d) * (U.A.N.j y)⁻¹, by simpa [Mx_proj_comp_j] using b, ?_⟩
        rw [map_mul, map_mul, map_inv]
        refine Commute.conj (mul_inv_eq_iff_eq_mul.1 ?_) _
        rw [mul_inv_rev, inv_inv, show ∀ a b c d e : U.E, a * b * c * (d * e) = a * (b * c * d) * e from fun _ _ _ _ _ => by group, hu]; group
    obtain ⟨Λ, hΛ⟩ := n3 p g 0 X U
    have b1 : U.CentralizerMovesPointFiniteIndex q := by simpa using bg 1
    rcases n2 p g 0 X U Λ q b1 (n0 p g X U q b1) with h | ⟨y, s, a, b⟩
    · exact .inl h
    · obtain ⟨w, -, c⟩ := hΛ _ s (bg y) a b
      exact .inr ⟨_, s, isConj_iff.2 ⟨y⁻¹ * w, by
        change y⁻¹ * w * U.A.N.S.c (Fin.last 0) s * (y⁻¹ * w)⁻¹ = q
        rw [show q = y⁻¹ * (y * q * y⁻¹) * y by group, c]; group⟩⟩
  have : (∀ U : Up Y, ∃ D, U.fo.Fr D) ∧ Nonempty (Up Y) := by
    induction t with
    | base => exact ⟨fun U => ⟨_, k U⟩, hU⟩
    | up t U ih =>
      obtain ⟨D, h⟩ := ih.1 U
      exact ⟨fun V => ⟨_, xf p g _ _ D V h⟩, xp p g _ _ D h⟩
  exact this.2
end ProPGrothendieck.MarkedExtensions₂
