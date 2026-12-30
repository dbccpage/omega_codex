import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
open scoped Pointwise
section
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
theorem t2Space_of_profinite (G : Type) [Group G] [TopologicalSpace G] [Pf G] : T2Space G := inferInstance
theorem isClosed_procyclic_closure (y : G) : IsClosed (Cyc y : Set G) := Subgroup.isClosed_topologicalClosure _
theorem self_mem_procyclic_closure (y : G) : y ∈ Cyc y := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
theorem procyclic_closure_le_of_mem {a y : G} (h : a ∈ Cyc y) : Cyc a ≤ Cyc y :=
  Subgroup.topologicalClosure_minimal _ (by rw [Subgroup.zpowers_le]; exact h) (isClosed_procyclic_closure y)
theorem map_mem_procyclic_closure (f : G →* H) (hf : Continuous f) {y c : G} (h : c ∈ Cyc y) : f c ∈ Cyc (f y) := by
  have h1 : Cyc y ≤ (Cyc (f y)).comap f := by
    refine Subgroup.topologicalClosure_minimal _ ?_ ?_
    · rw [Subgroup.zpowers_le]
      exact self_mem_procyclic_closure (f y)
    · exact (isClosed_procyclic_closure (f y)).preimage hf
  exact h1 h
theorem conj_mem_cyc_conj_of_mem (q : G) {y c : G} (h : c ∈ Cyc y) : q * c * q⁻¹ ∈ Cyc (q * y * q⁻¹) :=
  map_mem_procyclic_closure (MulAut.conj q).toMonoidHom (by show Continuous fun x => q * x * q⁻¹; fun_prop) h
theorem conj_inv_mem_procyclic_closure {q y w : G} (h : w ∈ Cyc (q * y * q⁻¹)) : q⁻¹ * w * q ∈ Cyc y := by
  have h1 := conj_mem_cyc_conj_of_mem q⁻¹ h
  have h2 : q⁻¹ * (q * y * q⁻¹) * q⁻¹⁻¹ = y := by group
  rw [h2, inv_inv] at h1
  exact h1
theorem inv_conj_mem_procyclic_closure_of_compact [CompactSpace G] {y x : G} (h : x * y * x⁻¹ ∈ Cyc y) : x⁻¹ * y * x ∈ Cyc y := by
  have h1 : ∀ c ∈ Cyc y, x * c * x⁻¹ ∈ Cyc y := fun c hc => procyclic_closure_le_of_mem h (conj_mem_cyc_conj_of_mem x hc)
  have h2 : ∀ n : ℕ, ∀ c ∈ Cyc y, x ^ n * c * (x ^ n)⁻¹ ∈ Cyc y := by
    intro n
    induction n with
    | zero => intro c hc; simpa using hc
    | succ n ih =>
      intro c hc
      have h3 := h1 _ (ih c hc)
      have h4 : x * (x ^ n * c * (x ^ n)⁻¹) * x⁻¹ = x ^ (n + 1) * c * (x ^ (n + 1))⁻¹ := by
        rw [pow_succ']; group
      rwa [h4] at h3
  have h3 : IsClosed {u : G | u * y * u⁻¹ ∈ Cyc y} := (isClosed_procyclic_closure y).preimage (f := fun u => u * y * u⁻¹) (by fun_prop)
  have h4 : x⁻¹ ∈ closure (Set.range (x ^ · : ℕ → G)) := by
    rw [← closure_range_zpow_eq_pow]
    exact subset_closure ⟨-1, by simp⟩
  have h5 : x⁻¹ ∈ {u : G | u * y * u⁻¹ ∈ Cyc y} :=
    closure_minimal (by rintro _ ⟨n, rfl⟩; exact h2 n y (self_mem_procyclic_closure y)) h3 h4
  simpa using h5
theorem eventually_mem_procyclic_closure_conj_open [CompactSpace G] [T2Space G] (y : G) (O : Subgroup G) (hO : IsOpen (O : Set G)) :
    ∀ᶠ w in 𝓝 y, ∀ q, w ∈ Cyc (q * y * q⁻¹) → ∃ o ∈ O, w ∈ Cyc (o * y * o⁻¹) := by
  let A : Set G := {q | ∃ o ∈ O, Cyc (q * y * q⁻¹) ≤ Cyc (o * y * o⁻¹)}
  have hA : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro q ⟨o, ho, h⟩
    have h0 : (fun u => u * q⁻¹) ⁻¹' (O : Set G) ∈ 𝓝 q :=
      (hO.preimage (by fun_prop)).mem_nhds (by simp [O.one_mem])
    filter_upwards [h0] with u hu
    refine ⟨u * q⁻¹ * o, O.mul_mem hu ho, fun w hw => ?_⟩
    have h1 := conj_mem_cyc_conj_of_mem (u * q⁻¹)⁻¹ hw
    have h2 : (u * q⁻¹)⁻¹ * (u * y * u⁻¹) * (u * q⁻¹)⁻¹⁻¹ = q * y * q⁻¹ := by group
    rw [h2] at h1
    have h3 := conj_mem_cyc_conj_of_mem (u * q⁻¹) (h h1)
    have h4 : u * q⁻¹ * ((u * q⁻¹)⁻¹ * w * (u * q⁻¹)⁻¹⁻¹) * (u * q⁻¹)⁻¹ = w := by group
    have h5 : u * q⁻¹ * (o * y * o⁻¹) * (u * q⁻¹)⁻¹ = u * q⁻¹ * o * y * (u * q⁻¹ * o)⁻¹ := by group
    rwa [h4, h5] at h3
  let T : Set (G × G) := {z | z.1 ∈ Aᶜ ∧ z.1⁻¹ * z.2 * z.1 ∈ Cyc y}
  have hT : IsClosed T := (hA.isClosed_compl.preimage continuous_fst).inter
    ((isClosed_procyclic_closure y).preimage (f := fun z : G × G => z.1⁻¹ * z.2 * z.1) (by fun_prop))
  have hS : IsClosed (Prod.snd '' T) := (hT.isCompact.image continuous_snd).isClosed
  have hy : y ∉ Prod.snd '' T := by
    rintro ⟨⟨q, w⟩, ⟨hq, h⟩, hw⟩
    have hw' : w = y := hw
    have h' : q⁻¹ * w * q ∈ Cyc y := h
    rw [hw'] at h'
    apply hq
    refine ⟨1, O.one_mem, ?_⟩
    have h6 := inv_conj_mem_procyclic_closure_of_compact (x := q⁻¹) (y := y) (by simpa using h')
    simpa using procyclic_closure_le_of_mem (a := q * y * q⁻¹) (by simpa using h6)
  filter_upwards [hS.isOpen_compl.mem_nhds hy] with w hw q hq
  by_contra hc
  exact hw ⟨(q, w), ⟨fun ⟨o, ho, h⟩ => hc ⟨o, ho, h hq⟩, conj_inv_mem_procyclic_closure hq⟩, rfl⟩
theorem mem_procyclic_closure_of_coe_mem (O : Subgroup G) {x w : O} (h : w.1 ∈ Cyc x.1) : w ∈ Cyc x := by
  have h2 : w ∈ closure (Subgroup.zpowers x : Set O) := by
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    refine closure_mono ?_ (show w.1 ∈ closure (Subgroup.zpowers x.1 : Set G) from h)
    rintro _ ⟨n, rfl⟩
    exact ⟨x ^ n, ⟨n, rfl⟩, by simp⟩
  exact h2
theorem isOpenMap_of_surjective_of_compact [CompactSpace G] [CompactSpace H] [T2Space H] (f : G →* H) (hf : Continuous f) (hs : Surjective f) : IsOpenMap f :=
  f.isOpenMap_of_sigmaCompact hs hf
theorem isOpenMap_of_isOpen_range_of_compact [CompactSpace G] [T2Space H] (f : G →* H) (hf : Continuous f) (ho : IsOpen (Set.range f)) : IsOpenMap f := by
  have : CompactSpace f.range := isCompact_iff_compactSpace.mp (by simpa using isCompact_range hf)
  have h1 : IsOpenMap f.rangeRestrict := isOpenMap_of_surjective_of_compact _ (continuous_induced_rng.2 hf) f.rangeRestrict_surjective
  have h2 : IsOpenMap (Subtype.val : f.range → H) := IsOpen.isOpenMap_subtype_val (by simpa using ho)
  exact h2.comp h1
end
section
variable {p : ℕ} [Fact p.Prime] {g n g' n' : ℕ} {K Ω P E D E' : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
  [Group D] [TopologicalSpace D] [Pf D] [Group E'] [TopologicalSpace E'] [Pf E']
  (X : Mx (cy p K Ω) g n P E) (ι : Ω →+* PadicAlgCl p) {k : IntermediateField K Ω} (X' : Mx (cy p k Ω) g' n' D E') {O : Subgroup P} (r : O →* D)
theorem ke_map_of_sq (h : IsQuotientOfOpenPart X X' r) (y : O) (hy : ClassPreservedAt X ι y.1) : ClassPreservedAt X' ι (r y) := by
  obtain ⟨hO, hr, -, R, m, hm, hms, hRO, hmj, hmπ⟩ := h
  have : T2Space E := t2Space_of_profinite E
  have : T2Space E' := t2Space_of_profinite E'
  have : T2Space P := t2Space_of_profinite P
  have : CompactSpace R := isCompact_iff_compactSpace.mp R.isClosed.isCompact
  have : IsTopologicalGroup R := inferInstanceAs (IsTopologicalGroup (R : Subgroup E))
  have mo : IsOpenMap m := isOpenMap_of_surjective_of_compact m hm hms
  have je : IsClosedEmbedding X.j := X.j.continuous_toFun.isClosedEmbedding X.inj
  have c1 := eventually_mem_procyclic_closure_conj_open y.1 O hO
  rw [je.isInducing.nhds_eq_comap, eventually_comap] at c1
  have t1 : Tendsto (fun z : R × padicAbsGaloisGroup p => z.1.1 * X.j y.1 * z.1.1⁻¹) (𝓝 1) (𝓝 (X.j y.1)) := by
    have h1 : Continuous (fun z : R × padicAbsGaloisGroup p => z.1.1 * X.j y.1 * z.1.1⁻¹) := by fun_prop
    simpa using h1.tendsto 1
  have t2 : Tendsto (fun z : R × padicAbsGaloisGroup p => ((z.1.1, z.2) : E × padicAbsGaloisGroup p)) (𝓝 1) (𝓝 1) := by
    have h1 : Continuous (fun z : R × padicAbsGaloisGroup p => ((z.1.1, z.2) : E × padicAbsGaloisGroup p)) := by fun_prop
    exact h1.tendsto 1
  have im := (mo.prodMap (IsOpenMap.id (X := padicAbsGaloisGroup p))).image_mem_nhds ((t1.eventually c1).and (t2.eventually hy))
  have e1 : Prod.map m id (1 : R × padicAbsGaloisGroup p) = 1 := Prod.ext (map_one m) rfl
  rw [e1] at im
  unfold ClassPreservedAt
  refine Filter.mem_of_superset im ?_
  rintro _ ⟨⟨e, s⟩, ⟨a1, a2⟩, rfl⟩ hz
  have hp : ((e.1, s) : E × padicAbsGaloisGroup p) ∈ PairsOverPlace X.π.toMonoidHom ι := fun t => (congrArg ι (hmπ e t)).symm.trans (hz t)
  obtain ⟨q, hq⟩ := a2 hp
  obtain ⟨w, hw, hwe⟩ := Subgroup.mem_map.mp hq
  have hwe' : X.j w = e.1 * X.j y.1 * e.1⁻¹ := hwe
  obtain ⟨o, ho, hwo⟩ := a1 w hwe' q hw
  have hyR : X.j y.1 ∈ R := (hRO _).mpr y.2
  have hwO : w ∈ O := (hRO w).mp (by rw [hwe']; exact mul_mem (mul_mem e.2 hyR) (inv_mem e.2))
  refine ⟨r ⟨o, ho⟩, Subgroup.mem_map.mpr ⟨r ⟨w, hwO⟩, ?_, ?_⟩⟩
  · have e2 : ((⟨o, ho⟩ * y * ⟨o, ho⟩⁻¹ : O) : P) = o * y.1 * o⁻¹ := by simp
    have h0 : (⟨w, hwO⟩ : O).1 ∈ Cyc ((⟨o, ho⟩ * y * ⟨o, ho⟩⁻¹ : O) : P) := by rw [e2]; exact hwo
    have h1 := map_mem_procyclic_closure r hr (mem_procyclic_closure_of_coe_mem O h0)
    rw [map_mul, map_mul, map_inv] at h1
    exact h1
  · have b1 := hmj ⟨w, hwO⟩ (e * ⟨X.j y.1, hyR⟩ * e⁻¹) hwe'.symm
    have b2 := hmj y ⟨X.j y.1, hyR⟩ rfl
    show X'.j (r ⟨w, hwO⟩) = m e * X'.j (r y) * (m e)⁻¹
    rw [← b1, map_mul, map_mul, map_inv, b2]
omit [Pf P] [Pf D] in
theorem isLocalCurveAction_of_retraction (h : IsQuotientOfOpenPart X X' r) (i : D →* O) (𝓙 : Set (Set D)) (hi : ∀ d, r (i d) = d) (hl : IsLocalCurveAction X ι 𝓙 (i ·)) : IsLocalCurveAction X' ι 𝓙 id := by
  obtain ⟨hO, hr, -, R, m, hm, hms, hRO, hmj, hmπ⟩ := h
  obtain ⟨N, κ, hN, hNP, hNo, hN1, hNκ, kk, hk, cm⟩ := hl
  have : T2Space E := t2Space_of_profinite E
  have : T2Space E' := t2Space_of_profinite E'
  have : CompactSpace R := isCompact_iff_compactSpace.mp R.isClosed.isCompact
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  let φ : R × padicAbsGaloisGroup p →* E × padicAbsGaloisGroup p := (SubgroupClass.subtype R).prodMap (MonoidHom.id _)
  let μ : R × padicAbsGaloisGroup p →* E' × padicAbsGaloisGroup p := m.prodMap (MonoidHom.id _)
  have hφ : Continuous φ := by
    show Continuous fun z : R × padicAbsGaloisGroup p => ((z.1.1, z.2) : E × padicAbsGaloisGroup p)
    fun_prop
  have hμ : Continuous μ := by
    show Continuous fun z : R × padicAbsGaloisGroup p => ((m z.1, z.2) : E' × padicAbsGaloisGroup p)
    fun_prop
  let N' : Subgroup (E' × padicAbsGaloisGroup p) := (N.comap φ).map μ
  have mem : ∀ (z : N) (hz : z.1.1 ∈ R), (m ⟨z.1.1, hz⟩, z.1.2) ∈ N' := fun z hz =>
    Subgroup.mem_map.mpr ⟨(⟨z.1.1, hz⟩, z.1.2), z.2, rfl⟩
  have lift : ∀ z' : N', ∃ z : N, ∃ hz : z.1.1 ∈ R, m ⟨z.1.1, hz⟩ = z'.1.1 ∧ z.1.2 = z'.1.2 := by
    rintro ⟨_, hz⟩
    obtain ⟨⟨e, s⟩, hx, rfl⟩ := Subgroup.mem_map.mp hz
    exact ⟨⟨(e.1, s), hx⟩, e.2, rfl, rfl⟩
  choose L hL1 hL2 hL3 using lift
  have F : ∀ (z : N) (hz : z.1.1 ∈ R) d, X'.j (κ z d) = m ⟨z.1.1, hz⟩ * X'.j d * (m ⟨z.1.1, hz⟩)⁻¹ := by
    intro z hz d
    have hd : X.j (i d).1 ∈ R := (hRO _).mpr (i d).2
    have b1 := hmj (i (κ z d)) (⟨z.1.1, hz⟩ * ⟨X.j (i d).1, hd⟩ * ⟨z.1.1, hz⟩⁻¹) (hNκ z d).symm
    have b2 := hmj (i d) ⟨X.j (i d).1, hd⟩ rfl
    rw [hi] at b1 b2
    rw [← b1, map_mul, map_mul, map_inv, b2]
  have G1 : ∀ (z' : N') d, X'.j (κ (L z') d) = z'.1.1 * X'.j d * z'.1.1⁻¹ := fun z' d => by
    rw [F _ (hL1 z'), hL2]
  let κ' : N' →* MulAut D := MonoidHom.mk' (fun z' => κ (L z')) (fun a b => by
    ext d
    apply X'.inj
    rw [MulAut.mul_apply, G1, G1, G1]
    show (a.1.1 * b.1.1) * X'.j d * (a.1.1 * b.1.1)⁻¹ = _
    group)
  refine ⟨N', κ', ?_, ?_, ?_, ?_, G1, ?_⟩
  · have h1 : IsClosed ((N.comap φ : Subgroup _) : Set (R × padicAbsGaloisGroup p)) := hN.preimage hφ
    exact (h1.isCompact.image hμ).isClosed
  · rintro _ ⟨⟨e, s⟩, hx, rfl⟩ t
    exact (congrArg ι (hmπ e t)).trans (hNP hx t)
  · let f : N →* padicAbsGaloisGroup p := (MonoidHom.snd E (padicAbsGaloisGroup p)).comp N.subtype
    have hf : Continuous f := by
      show Continuous fun z : N => z.1.2
      fun_prop
    have hr' : Set.range f = Prod.snd '' (N : Set (E × padicAbsGaloisGroup p)) := by
      ext s
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨z.1, z.2, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, hz⟩, rfl⟩
    have fo : IsOpenMap f := isOpenMap_of_isOpen_range_of_compact f hf (hr' ▸ hNo)
    have hU : IsOpen {z : N | z.1.1 ∈ R} := R.isOpen.preimage (f := fun z : N => z.1.1) (by fun_prop)
    have he : Prod.snd '' (N' : Set (E' × padicAbsGaloisGroup p)) = f '' {z : N | z.1.1 ∈ R} := by
      ext s
      constructor
      · rintro ⟨z', hz', rfl⟩
        exact ⟨L ⟨z', hz'⟩, hL1 _, hL3 _⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨_, mem z hz, rfl⟩
    rw [he]
    exact fo _ hU
  · intro z
    constructor
    · rintro ⟨hz, h2⟩
      obtain ⟨⟨e, s⟩, hx, rfl⟩ := Subgroup.mem_map.mp hz
      obtain ⟨d, hd⟩ := (hN1 (e.1, s)).mp ⟨hx, h2⟩
      have b := hmj (i d) e (congrArg Prod.fst hd)
      rw [hi] at b
      exact ⟨d, Prod.ext b h2⟩
    · rintro ⟨d, rfl⟩
      have hd : X.j (i d).1 ∈ R := (hRO _).mpr (i d).2
      have b := hmj (i d) ⟨X.j (i d).1, hd⟩ rfl
      rw [hi] at b
      exact ⟨Subgroup.mem_map.mpr ⟨(⟨X.j (i d).1, hd⟩, 1), ((hN1 _).mpr ⟨d, rfl⟩).1, Prod.ext b rfl⟩, rfl⟩
  · obtain ⟨Ω', i1, i2, i3, M, C, θ, hh, mc, H⟩ := cm
    exact ⟨kk, hk, Ω', i1, i2, i3, M, C, θ, hh, mc, fun s σ c h1 ⟨e', _, h2, h3⟩ =>
      H s σ c h1 ⟨L e', trivial, by show ⇑σ = ⇑((L e').1.2); rw [hL3 e']; exact h2, h3⟩⟩
end
theorem localDataTransfer_of (_ : ShrinkingClaim) : LocalDataTransfer := by
  intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X _ _ g' n' D E' _ _ _ _ _ _ k O X' r _ hs ι
  exact ⟨fun y hy => ke_map_of_sq X ι X' r hs y hy, fun i 𝓙 _ hi hl => isLocalCurveAction_of_retraction X ι X' r hs i 𝓙 hi hl⟩
end ProPGrothendieck.MotivicMarkedExtensions
