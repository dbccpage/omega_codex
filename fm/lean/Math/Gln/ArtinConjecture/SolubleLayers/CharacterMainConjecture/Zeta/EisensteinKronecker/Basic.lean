import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.ThetaTower

open Matrix Filter Topology
namespace ArtinSoluble.C.Zeta.EisensteinKronecker
open Z.K
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n] [DecidableEq n]
  {N d r : ℕ} {o : Fin d ≃ n × X.Φ} {g h : GL n k} {y y' : n → k} {c c' : Cx X n N} {φ φ' : (n → k) → ℂ}
  (f : List (ChartCandidate (n × X.Φ)) → Fn (n × X.Φ))

theorem tower_basis : (tower X n N).HasBasis (fun a : k => ∀ σ ∈ X.Φ, ‖X.ι (σ a)‖ = p ^ N)
    fun a => {x | ∀ i, IsIntegral ℤ (x i / a)} := by
  refine hasBasis_biInf_principal' (fun a ha b hb => ?_) ⟨((p : k) ^ N)⁻¹, by simp [CechFormalProperties.norm_p]⟩
  obtain ⟨s, h1, h2, h3⟩ := CechFormalProperties.exists_unit_den (X := X) (x := a / b) fun σ h => by simp [ha σ h, hb σ h, div_self_le_one]
  have a0 := CechFormalProperties.ne_of_norm ha
  have s0 := CechFormalProperties.ne_of_norm (N := 0) h3
  refine ⟨s * a, fun σ h => by simp [ha σ h, h3 σ h], fun x h i => ?_, fun x h i => ?_⟩
  · rw [show x i / a = s * (x i / (s * a)) by field_simp]; exact h1.mul (h i)
  · rw [show x i / b = s * (a / b) * (x i / (s * a)) by field_simp]; exact h2.mul (h i)

theorem far_basis : (far X n N).HasBasis (fun D : ℕ => D ≠ 0) fun D => {s | ∀ U ∈ s, U ∈ missing X n N D} := by
  exact CechFormalProperties.chartsAvoidingLatticeFilter_basis.lift' fun _ _ le _ h U k => le (h U k)

theorem CechFormalProperties.chartsAvoidingLatticeFilter_chart : ∀ᶠ U in chartsAvoidingLatticeFilter X n N, IsChart X N U := CechFormalProperties.chartsAvoidingLatticeFilter_basis.eventually_iff.2 ⟨1, one_ne_zero, fun _ h => h.1⟩

theorem CechFormalProperties.far_chart : ∀ᶠ s in far X n N, ∀ U ∈ s, IsChart X N U :=
  far_basis.eventually_iff.2 ⟨1, one_ne_zero, fun _ h U k => (h U k).1⟩

theorem CechFormalProperties.out_eq : Quotient.out (f : Cx X n N) =ᶠ[far X n N] f := Germ.coe_eq.1 (Quotient.out_eq _)

theorem CechFormalProperties.act_eq (hg : Tendsto (g⁻¹.val *ᵥ ·) (tower X n N) (tower X n N)) :
    act g (f : Cx X n N) = ↑fun s : List (ChartCandidate (n × X.Φ)) => Fn.pull (X.gl g) (f (s.map (ChartCandidate.pull (X.gl g⁻¹)))) :=
  have : Tendsto (List.map (ChartCandidate.pull (X.gl g⁻¹))) (far X n N) (far X n N) := tendsto_lift'.2 fun _ h =>
    mem_of_superset (mem_lift' (mem_map.1 (CechFormalProperties.tendsto_chartsAvoidingLatticeFilter hg h))) fun _ k => List.forall_mem_map.2 k
  Germ.coe_eq.2 (((CechFormalProperties.out_eq f).comp_tendsto this).fun_comp (Fn.pull (X.gl g)))

theorem CechFormalProperties.coe_mem {S : List (ChartCandidate (n × X.Φ)) → AddSubgroup (Fn (n × X.Φ))}
    (h : ∀ᶠ s in far X n N, f s ∈ if s.length = r then S s else ⊥) : (f : Cx X n N) ∈ cochains X N S r := by
  classical
  exact ⟨fun s => if f s ∈ (if s.length = r then S s else ⊥) then f s else 0,
    fun s _ => ite_mem.2 ⟨id, fun _ => AddSubgroup.zero_mem _⟩, Germ.coe_eq.2 (h.mono fun _ k => if_pos k)⟩

theorem IsChart.isUnit {U : ChartCandidate (n × X.Φ)} (h : IsChart X N U) : IsUnit (U.2 : Fn (n × X.Φ)) := by
  exact isUnit_iff_exists_inv.2 ⟨↑(U.2⁻¹), Germ.coe_eq.2 ((CechFormalProperties.ok_of_isChart h).ne.mono fun _ k => mul_inv_cancel₀ k)⟩

theorem mem_sec {s} (hs : ∀ U ∈ s, IsChart X N U) {F} : F ∈ sec X N y s ↔
    ∃ (m : ℕ) (θ : _), IsTheta X N y (m • (s.map Prod.fst).sum) θ ∧ F = ↑(θ / den s ^ m) := by
  refine ⟨fun h => ?_, fun h => AddSubgroup.subset_closure h⟩
  induction h using AddSubgroup.closure_induction with
  | mem _ h => exact h
  | zero => exact ⟨0, 0, CechFormalProperties.theta_zero, by rw [pow_zero, div_one]; rfl⟩
  | add _ _ _ _ a b =>
    obtain ⟨m, a, ha, rfl⟩ := a
    obtain ⟨l, b, hb, rfl⟩ := b
    refine ⟨_, _, CechFormalProperties.theta_add ?_ ?_, (CechFormalProperties.ok_den_of_forall fun U h => CechFormalProperties.ok_of_isChart (hs U h)).frac_add a b m l⟩
    · rw [add_smul]; exact CechFormalProperties.theta_mul ha (CechFormalProperties.theta_pow (CechFormalProperties.theta_den hs) l)
    · rw [add_comm, add_smul, mul_comm]; exact CechFormalProperties.theta_mul hb (CechFormalProperties.theta_pow (CechFormalProperties.theta_den hs) m)
  | neg _ _ a =>
    obtain ⟨m, a, ha, rfl⟩ := a
    exact ⟨m, _, CechFormalProperties.theta_smul (c := -1) ha (by simp), congrArg Germ.ofFun (funext fun z => by simp [neg_div])⟩

theorem mem_stalk {s} (hs : ∀ U ∈ s, IsChart X N U) {F} : F ∈ stalk X N y s ↔
    ∃ U, IsChart X N U ∧ ‖X.ι (U.2 0)‖ = 1 ∧ F ∈ sec X N y (U :: s) := by
  have := nonempty_subtype.2 (CechFormalProperties.exists_orig X n N)
  rw [stalk, iSup_subtype', AddSubgroup.mem_iSup_of_directed]
  · exact ⟨fun ⟨U, h⟩ => ⟨U, U.2.1, U.2.2, h⟩, fun ⟨U, a, b, h⟩ => ⟨⟨U, a, b⟩, h⟩⟩
  rintro ⟨U, hU⟩ ⟨V, hV⟩
  have e : sec X N y (U :: V :: s) = sec X N y ((U.1 + V.1, U.2 * V.2) :: s) := by
    simp only [sec, CechFormalProperties.den_cons, List.map_cons, List.sum_cons, mul_assoc, add_assoc]
  refine ⟨⟨_, CechFormalProperties.orig_mul hU hV⟩, ?_, ?_⟩ <;> exact
    (CechFormalProperties.sec_mono (List.forall_mem_cons.2 ⟨hU.1, List.forall_mem_cons.2 ⟨hV.1, hs⟩⟩) (by simp)).trans e.le

theorem cechDifferential_coe : dC (f : Cx X n N) = ↑(cob f) := by
  obtain ⟨D, h0, h⟩ := far_basis.eventually_iff.1 (CechFormalProperties.out_eq (N := N) f)
  exact Germ.coe_eq.2 (far_basis.eventually_iff.2 ⟨D, h0, fun s hs => cob_congr fun t le _ => h fun U k => hs U (le k)⟩)

theorem atNil_coe : atNil (f : Cx X n N) = f [] := by
  obtain ⟨D, -, h⟩ := far_basis.eventually_iff.1 (CechFormalProperties.out_eq (N := N) f)
  exact @h [] (by simp)

theorem act_coe (hg : IsAut X g) :
    act g (f : Cx X n N) = ↑fun s : List (ChartCandidate (n × X.Φ)) => Fn.pull (X.gl g) (f (s.map (ChartCandidate.pull (X.gl g⁻¹)))) := by
  exact CechFormalProperties.act_eq f (CechFormalProperties.tendsto_aut (CechFormalProperties.aut_inv hg))

theorem cechDifferential_add : dC (c + c') = dC c + dC c' := by
  refine Germ.inductionOn₂ c c' fun f f' => ?_
  simp only [← Germ.coe_add, cechDifferential_coe]
  exact congrArg _ (funext fun _ => cob_add)

theorem cechDifferential_cechDifferential : dC (dC c) = 0 := by
  refine c.inductionOn fun f => ?_
  rw [cechDifferential_coe, cechDifferential_coe]
  exact congrArg Germ.ofFun (funext fun _ => cob_cob)

theorem atNil_add : atNil (c + c') = atNil c + atNil c' := by
  exact Germ.inductionOn₂ c c' fun f f' => by simp only [← Germ.coe_add, atNil_coe, Pi.add_apply]

theorem act_add (hg : IsAut X g) : act g (c + c') = act g c + act g c' := by
  refine Germ.inductionOn₂ c c' fun f f' => ?_
  simp only [← Germ.coe_add, act_coe _ hg]
  exact congrArg _ (funext fun _ => map_add (CechFormalProperties.pullHom (X.gl g)) _ _)

theorem act_one : act 1 c = c := by
  refine c.inductionOn fun f => ?_
  rw [CechFormalProperties.act_eq (g := 1) f (tendsto_id.congr fun x => (one_mulVec x).symm)]
  simp only [inv_one, map_one, CechFormalProperties.pull_one, CechFormalProperties.index_pull_one, List.map_id]

theorem act_mul (hg : IsAut X g) (hh : IsAut X h) : act (g * h) c = act h (act g c) := by
  refine c.inductionOn fun f => ?_
  rw [act_coe _ hg, act_coe _ hh, CechFormalProperties.act_eq (g := g * h) f
    (((CechFormalProperties.tendsto_aut (CechFormalProperties.aut_inv hh)).comp (CechFormalProperties.tendsto_aut (CechFormalProperties.aut_inv hg))).congr fun x => mulVec_mulVec _ _ _)]
  simp only [_root_.mul_inv_rev, map_mul, CechFormalProperties.pull_mul, CechFormalProperties.chartCandidate_pull_mul, List.map_map]

theorem cechDifferential_act (hg : IsAut X g) : dC (act g c) = act g (dC c) := by
  refine c.inductionOn fun f => ?_
  simp only [act_coe _ hg, cechDifferential_coe, cob_map]
  exact congrArg _ (funext fun _ => (map_cob (CechFormalProperties.pullHom (X.gl g)) _ _).symm)

theorem atNil_act (hg : IsAut X g) : atNil (act g c) = Fn.pull (X.gl g) (atNil c) := by
  exact c.inductionOn fun f => by rw [act_coe _ hg, atNil_coe, atNil_coe, List.map_nil]

theorem atNil_mem (hc : c ∈ loc X N y 0) : atNil c ∈ stalk X N y [] := by
  obtain ⟨f, h, rfl⟩ := hc
  rw [Germ.coe_coeAddHom, atNil_coe]
  exact h [] trivial

theorem glob_le : glob X N y r ≤ loc X N y r := by
  rintro _ ⟨f, h, rfl⟩
  refine CechFormalProperties.coe_mem f (CechFormalProperties.far_chart.mono fun s hs => ?_)
  replace h := (AddSubgroup.mem_pi _).1 h s trivial
  split_ifs at h ⊢
  exacts [CechFormalProperties.sec_le_stalk hs h, h]

theorem CechFormalProperties.cechDifferential_mem_cochains {S : List (ChartCandidate (n × X.Φ)) → AddSubgroup (Fn (n × X.Φ))} (hc : c ∈ cochains X N S r)
    (hS : ∀ s t, (∀ U ∈ s, IsChart X N U) → t ⊆ s → S t ≤ S s) : dC c ∈ cochains X N S (r + 1) := by
  obtain ⟨f, h, rfl⟩ := hc
  rw [Germ.coe_coeAddHom, cechDifferential_coe]
  refine CechFormalProperties.coe_mem _ (CechFormalProperties.far_chart.mono fun s hs => cob_mem fun t le e => ?_)
  replace h := (AddSubgroup.mem_pi _).1 h t trivial
  simp only [← e, add_left_inj]
  split_ifs at h ⊢
  exacts [hS s t hs le h, h]

theorem CechFormalProperties.act_mem {S S' : List (ChartCandidate (n × X.Φ)) → AddSubgroup (Fn (n × X.Φ))} (hg : IsAut X g) (hc : c ∈ cochains X N S r)
    (hS : ∀ s, S s ≤ (S' (s.map (ChartCandidate.pull (X.gl g)))).comap (CechFormalProperties.pullHom (X.gl g))) : act g c ∈ cochains X N S' r := by
  obtain ⟨f, h, rfl⟩ := hc
  rw [Germ.coe_coeAddHom, act_coe _ hg, map_inv]
  refine CechFormalProperties.coe_mem _ (.of_forall fun s => ?_)
  replace h := (AddSubgroup.mem_pi _).1 h (s.map (ChartCandidate.pull (X.gl g)⁻¹)) trivial
  rw [List.length_map] at h
  split_ifs at h ⊢
  · have := hS _ h
    rwa [CechFormalProperties.index_pull_inv_pull] at this
  · rw [AddSubgroup.mem_bot.1 h]; exact map_zero (CechFormalProperties.pullHom (X.gl g))

theorem cechDifferential_mem_glob (hc : c ∈ glob X N y r) : dC c ∈ glob X N y (r + 1) := by
  exact CechFormalProperties.cechDifferential_mem_cochains hc fun _ _ => CechFormalProperties.sec_mono

theorem cechDifferential_mem_loc (hc : c ∈ loc X N y r) : dC c ∈ loc X N y (r + 1) := by
  exact CechFormalProperties.cechDifferential_mem_cochains hc fun _ _ => CechFormalProperties.stalk_mono

theorem act_glob (hg : IsAut X g) (e : Dvd X N (y ᵥ* g.val - y')) (hc : c ∈ glob X N y r) : act g c ∈ glob X N y' r := by
  exact CechFormalProperties.act_mem hg hc (CechFormalProperties.sec_pull hg e)

theorem act_loc (hg : IsAut X g) (e : Dvd X N (y ᵥ* g.val - y')) (hc : c ∈ loc X N y r) : act g c ∈ loc X N y' r := by
  exact CechFormalProperties.act_mem hg hc (CechFormalProperties.stalk_pull hg e)

theorem hasPoles_zero : HasPoles o (0 : Cx X n N) 0 := by
  exact ⟨0, rfl, _, CechFormalProperties.chartsAvoidingLatticeFilter_chart, fun x => CechFormalProperties.Pole.poleAt
    ⟨0, fun _ => 0, fun _ _ => zero_mem _, fun _ => zero_mem _, by simp, by simp⟩ fun _ => CechFormalProperties.ok_of_isChart⟩

theorem HasPoles.sub (h : HasPoles o c φ) (h' : HasPoles o c' φ') : HasPoles o (c - c') (φ - φ') := by
  obtain ⟨f, rfl, S, hS, h⟩ := h
  obtain ⟨f', rfl, S', hS', h'⟩ := h'
  exact ⟨f - f', rfl, _, inter_mem CechFormalProperties.chartsAvoidingLatticeFilter_chart (inter_mem hS hS'), fun x =>
    CechFormalProperties.Pole.poleAt (.sub (CechFormalProperties.pole_of (h x) fun _ k => k.2.1) (CechFormalProperties.pole_of (h' x) fun _ k => k.2.2)) fun _ k => CechFormalProperties.ok_of_isChart k.1⟩

theorem HasPoles.act (h : HasPoles o c φ) (hg : IsAut X g) : HasPoles o (act g c) fun x => φ (g.val *ᵥ x) := by
  obtain ⟨f, rfl, S, hS, h⟩ := h
  refine ⟨_, (act_coe f hg).symm, _, inter_mem CechFormalProperties.chartsAvoidingLatticeFilter_chart (CechFormalProperties.tendsto_chartsAvoidingLatticeFilter (CechFormalProperties.tendsto_aut (CechFormalProperties.aut_inv hg)) hS), fun x => ?_⟩
  rw [map_inv]
  exact CechFormalProperties.Pole.poleAt (CechFormalProperties.Pole.pull (S := S) (by rw [CechFormalProperties.gl_emb]; exact CechFormalProperties.pole_of (h _) le_rfl) fun _ k => k.2)
    fun _ k => CechFormalProperties.ok_of_isChart k.1

end ArtinSoluble.C.Zeta.EisensteinKronecker
