import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.IntermediateStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
open Filter Topology

theorem mem_zpowers_of_orderOf_eq {Q : Type} [Group Q] [Finite Q] {c x y : Q}
    (hx : x ∈ Subgroup.zpowers c) (hy : y ∈ Subgroup.zpowers c) (h : orderOf x = orderOf y) :
    y ∈ Subgroup.zpowers x := by
  obtain ⟨i, rfl⟩ := mem_powers_iff_mem_zpowers.2 hx
  obtain ⟨j, rfl⟩ := mem_powers_iff_mem_zpowers.2 hy
  have hg : (orderOf c).gcd i = (orderOf c).gcd j := by
    simp only [orderOf_pow] at h
    rw [← Nat.div_div_self (Nat.gcd_dvd_left _ i) (orderOf_pos c).ne', h,
      Nat.div_div_self (Nat.gcd_dvd_left _ j) (orderOf_pos c).ne']
  obtain ⟨k, hk⟩ := hg ▸ Nat.gcd_dvd_right (orderOf c) j
  show c ^ j ∈ Subgroup.zpowers (c ^ i)
  rw [hk, pow_mul]
  refine pow_mem ?_ _
  rw [← zpow_natCast c (Nat.gcd _ _), Nat.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul]
  simp

section groups
variable {G H Q : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [Group Q]
  {x y c d : G} {p : ℕ}

theorem IsProP.map (h : IsProP p y) (φ : G →* H) (hφ : Continuous φ) : IsProP p (φ y) := by
  simpa [IsProP, Function.comp_def] using (hφ.tendsto 1).comp h

theorem isProP_map_iff (φ : G →* H) (hφ : IsInducing φ) : IsProP p (φ y) ↔ IsProP p y := by
  simp [IsProP, hφ.tendsto_nhds_iff, Function.comp_def]

theorem isProP_coe {D : Subgroup G} {y : D} : IsProP p (y : G) ↔ IsProP p y :=
  isProP_map_iff D.subtype .subtypeVal

theorem IsProP.exists_pow_mem (h : IsProP p y) {U : Subgroup G} (hU : IsOpen (U : Set G)) :
    ∃ m, y ^ p ^ m ∈ U := (Tendsto.eventually_mem h (hU.mem_nhds U.one_mem)).exists

variable [IsTopologicalGroup G] [IsTopologicalGroup H]

theorem IsProP.conj (h : IsProP p y) (d : G) : IsProP p (d * y * d⁻¹) :=
  h.map (MulAut.conj d).toMonoidHom (IsTopologicalGroup.continuous_conj d)

theorem mem_procyclicClosure_self (x : G) : x ∈ procyclicClosure x := subset_closure (Subgroup.mem_zpowers x)

theorem isClosed_procyclicClosure (x : G) : IsClosed (procyclicClosure x : Set G) := isClosed_closure

theorem procyclicClosure_le {D : Subgroup G} (hD : IsClosed (D : Set G)) (hx : x ∈ D) : procyclicClosure x ≤ D :=
  Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 hx) hD

theorem procyclicClosure_mono (h : x ∈ procyclicClosure y) : procyclicClosure x ≤ procyclicClosure y :=
  procyclicClosure_le (isClosed_procyclicClosure y) h

theorem procyclicClosure_inv (x : G) : procyclicClosure x⁻¹ = procyclicClosure x := by simp [procyclicClosure]

theorem map_mem_procyclicClosure (φ : G →* H) (hφ : Continuous φ) (h : x ∈ procyclicClosure y) :
    φ x ∈ procyclicClosure (φ y) :=
  procyclicClosure_le (D := (procyclicClosure (φ y)).comap φ) ((isClosed_procyclicClosure _).preimage hφ)
    (mem_procyclicClosure_self _) h

theorem map_mem_procyclicClosure_iff (φ : G →* H) (hφ : IsInducing φ) :
    φ x ∈ procyclicClosure (φ y) ↔ x ∈ procyclicClosure y := by
  show φ x ∈ closure _ ↔ x ∈ closure _
  rw [hφ.closure_eq_preimage_closure_image, ← MonoidHom.map_zpowers]
  rfl

theorem coe_mem_procyclicClosure {D : Subgroup G} {x y : D} :
    (x : G) ∈ procyclicClosure (y : G) ↔ x ∈ procyclicClosure y := map_mem_procyclicClosure_iff D.subtype .subtypeVal

theorem conj_mem_procyclicClosure (h : x ∈ procyclicClosure y) (d : G) : d * x * d⁻¹ ∈ procyclicClosure (d * y * d⁻¹) :=
  map_mem_procyclicClosure (MulAut.conj d).toMonoidHom (IsTopologicalGroup.continuous_conj d) h

theorem mem_procyclicClosure_conj : x ∈ procyclicClosure (d * y * d⁻¹) ↔ d⁻¹ * x * d ∈ procyclicClosure y :=
  ⟨fun h => by simpa [mul_assoc] using conj_mem_procyclicClosure h d⁻¹,
    fun h => by simpa [mul_assoc] using conj_mem_procyclicClosure h d⟩

theorem map_mem_zpowers {φ : G →* Q} (hφ : IsLocallyConstant φ) (h : x ∈ procyclicClosure y) :
    φ x ∈ Subgroup.zpowers (φ y) :=
  procyclicClosure_le (D := (Subgroup.zpowers (φ y)).comap φ) ⟨hφ (Subgroup.zpowers (φ y) : Set Q)ᶜ⟩
    (Subgroup.mem_zpowers _) h

theorem commute_of_mem_procyclicClosure [T2Space G] (hx : x ∈ procyclicClosure c) (hy : y ∈ procyclicClosure c) :
    Commute x y := by
  have key {u z : G} (hu : u * c = c * u) (hz : z ∈ procyclicClosure c) : u * z = z * u :=
    procyclicClosure_le (D := Subgroup.centralizer {u}) (Set.isClosed_centralizer _)
      (fun _ h => h ▸ hu) hz u rfl
  exact key (key rfl hx).symm hy

theorem isLocallyConstant_mk (N : OpenNormalSubgroup G) :
    IsLocallyConstant (QuotientGroup.mk' N.toSubgroup) :=
  have := QuotientGroup.discreteTopology N.isOpen
  (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk

variable [CompactSpace G]

theorem map_procyclicClosure [T2Space H] (φ : G →* H) (hφ : Continuous φ) (x : G) :
    (procyclicClosure x).map φ = procyclicClosure (φ x) :=
  le_antisymm (Subgroup.map_le_iff_le_comap.2 fun _ => map_mem_procyclicClosure φ hφ)
    (procyclicClosure_le (hφ.isClosedMap _ (isClosed_procyclicClosure x)) ⟨x, mem_procyclicClosure_self x, rfl⟩)

variable [TotallyDisconnectedSpace G]

theorem exists_openNormal {P : G → Prop} (h : ∀ᶠ n in 𝓝 1, P n) :
    ∃ N : OpenNormalSubgroup G, ∀ n ∈ N.toSubgroup, P n := by
  obtain ⟨U, hU, ho, h1⟩ := eventually_nhds_iff.1 h
  exact (ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1).imp
    fun N hN n hn => hU n (hN hn)

theorem mem_procyclicClosure_iff : x ∈ procyclicClosure y ↔
    ∀ N : OpenNormalSubgroup G, (x : G ⧸ N.toSubgroup) ∈ Subgroup.zpowers (y : G ⧸ N.toSubgroup) := by
  refine ⟨fun h N => map_mem_zpowers (isLocallyConstant_mk N) h, fun h => ?_⟩
  by_contra hx
  obtain ⟨N, hN⟩ := exists_openNormal (P := fun n => x * n ∉ procyclicClosure y)
    (((isClosed_procyclicClosure y).isOpen_compl.preimage (by fun_prop : Continuous (x * ·))).mem_nhds
      (by simpa using hx))
  obtain ⟨k, hk⟩ := h N
  exact hN (x⁻¹ * y ^ k) (QuotientGroup.eq.1 hk.symm)
    (by simpa using zpow_mem (mem_procyclicClosure_self y) k)

theorem mem_procyclicClosure_of_isConj (hx : x ∈ procyclicClosure c) (hy : y ∈ procyclicClosure c) (h : IsConj x y) :
    y ∈ procyclicClosure x := by
  refine mem_procyclicClosure_iff.2 fun N =>
    mem_zpowers_of_orderOf_eq (mem_procyclicClosure_iff.1 hx N) (mem_procyclicClosure_iff.1 hy N) ?_
  obtain ⟨u, hu⟩ := (QuotientGroup.mk' N.toSubgroup).map_isConj h
  exact hu.orderOf_eq

theorem isProP_iff : IsProP p y ↔ ∀ N : OpenNormalSubgroup G, ∃ m, y ^ p ^ m ∈ N.toSubgroup := by
  refine ⟨fun h N => h.exists_pow_mem N.isOpen, fun h U hU => ?_⟩
  obtain ⟨N, hN⟩ := exists_openNormal (P := (· ∈ U)) hU
  obtain ⟨m, hm⟩ := h N
  refine mem_atTop_sets.2 ⟨m, fun k hk => hN _ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  simpa only [pow_add, pow_mul] using pow_mem hm (p ^ k)

theorem IsProP.of_mem (h : IsProP p y) (hx : x ∈ procyclicClosure y) : IsProP p x := by
  refine isProP_iff.2 fun N => (isProP_iff.1 h N).imp fun m hm => ?_
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← orderOf_dvd_iff_pow_eq_one] at hm ⊢
  exact (orderOf_dvd_of_mem_zpowers (mem_procyclicClosure_iff.1 hx N)).trans hm

theorem exists_proP (hp : p.Prime) (x : G) : ∃ y ∈ procyclicClosure x, IsProP p y ∧
    ∀ (Q : Type) [Group Q] (φ : G →* Q), IsLocallyConstant φ → ∃ k : ℕ, ¬ p ∣ k ∧ φ y = φ x ^ k := by
  obtain ⟨y, hy, h⟩ := (isClosed_procyclicClosure x).isCompact.exists_mapClusterPt (f := atTop)
    (u := fun n : ℕ => x ^ ordCompl[p] n.factorial)
    (tendsto_principal.2 (.of_forall fun _ => pow_mem (mem_procyclicClosure_self x) _))
  have key (Q : Type) [Group Q] (φ : G →* Q) (hφ : IsLocallyConstant φ) (m : ℕ) :
      ∃ n ≥ m, φ (x ^ ordCompl[p] n.factorial) = φ y :=
    frequently_atTop.1 (h.frequently (hφ.eventually_eq y)) m
  refine ⟨y, hy, isProP_iff.2 fun N => ?_, fun Q _ φ hφ => ?_⟩
  · obtain ⟨n, hn, e⟩ := key _ _ (isLocallyConstant_mk N) (orderOf (x : G ⧸ N.toSubgroup))
    refine ⟨n.factorial.factorization p, ?_⟩
    simp only [QuotientGroup.mk'_apply, QuotientGroup.mk_pow] at e
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← e, ← pow_mul',
      Nat.ordProj_mul_ordCompl_eq_self, ← orderOf_dvd_iff_pow_eq_one]
    exact Nat.dvd_factorial (orderOf_pos _) hn
  · obtain ⟨n, -, e⟩ := key Q φ hφ 0
    exact ⟨_, Nat.not_dvd_ordCompl hp n.factorial_ne_zero, by rw [← e, map_pow]⟩

theorem exists_proP_of_dvd (hp : p.Prime) {φ : G →* Q} (hφ : IsLocallyConstant φ)
    (h : p ∣ orderOf (φ x)) : ∃ y ∈ procyclicClosure x, φ y ≠ 1 ∧ IsProP p y := by
  obtain ⟨y, hy, hyp, H⟩ := exists_proP hp x
  obtain ⟨k, hk, e⟩ := H Q φ hφ
  exact ⟨y, hy, fun h1 => hk (h.trans (orderOf_dvd_of_pow_eq_one (e ▸ h1))), hyp⟩

theorem exists_proP_of_ne_one (hx : x ≠ 1) :
    ∃ p : ℕ, p.Prime ∧ ∃ y ∈ procyclicClosure x, y ≠ 1 ∧ IsProP p y := by
  obtain ⟨N, hN⟩ := exists_openNormal (eventually_ne_nhds hx.symm)
  obtain ⟨p, hp, h⟩ := Nat.exists_prime_and_dvd (n := orderOf (x : G ⧸ N.toSubgroup))
    fun h => hN x ((QuotientGroup.eq_one_iff x).1 (orderOf_eq_one_iff.1 h)) rfl
  obtain ⟨y, hy, h1, hyp⟩ := exists_proP_of_dvd hp (isLocallyConstant_mk N) h
  exact ⟨p, hp, y, hy, fun h => h1 (by rw [h, map_one]), hyp⟩

end groups

variable {K : Type} [Field K] {X : Extension K} {y z : X.Δ}

theorem continuous_conjNormal (e : X.E) : Continuous (MulAut.conjNormal e : MulAut X.Δ) :=
  continuous_induced_rng.2 (by simp only [Function.comp_def, MulAut.conjNormal_apply]; fun_prop)

theorem conjNormal_mem_procyclicClosure (h : z ∈ procyclicClosure y) (e : X.E) :
    MulAut.conjNormal e z ∈ procyclicClosure (MulAut.conjNormal e y) :=
  map_mem_procyclicClosure (MulAut.conjNormal (H := X.Δ) e).toMonoidHom (continuous_conjNormal e) h

theorem conjNormal_mem_procyclicClosure_conj {e : X.E} {d : X.Δ} :
    MulAut.conjNormal e y ∈ procyclicClosure (d * z * d⁻¹) ↔
      MulAut.conjNormal ((d : X.E)⁻¹ * e) y ∈ procyclicClosure z := by
  rw [mem_procyclicClosure_conj, ← coe_mem_procyclicClosure, ← coe_mem_procyclicClosure]
  simp only [MulAut.conjNormal_apply, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv,
    mul_assoc]

theorem procyclicClosure_conjNormal_eq {e e' : X.E} (h : MulAut.conjNormal e y ∈ procyclicClosure z)
    (h' : MulAut.conjNormal e' y ∈ procyclicClosure z) :
    procyclicClosure (MulAut.conjNormal e y) = procyclicClosure (MulAut.conjNormal e' y) := by
  have hc : IsConj (MulAut.conjNormal e y : X.E) (MulAut.conjNormal e' y) :=
    isConj_iff.2 ⟨e' * e⁻¹, by simp only [MulAut.conjNormal_apply]; group⟩
  rw [← coe_mem_procyclicClosure] at h h'
  exact le_antisymm (procyclicClosure_mono (coe_mem_procyclicClosure.1 (mem_procyclicClosure_of_isConj h' h hc.symm)))
    (procyclicClosure_mono (coe_mem_procyclicClosure.1 (mem_procyclicClosure_of_isConj h h' hc)))

private theorem inv_mul_mem {e e' : X.E} (h : MulAut.conjNormal e y ∈ procyclicClosure z)
    (h' : MulAut.conjNormal e' y ∈ procyclicClosure z) : MulAut.conjNormal (e⁻¹ * e') y ∈ procyclicClosure y := by
  simpa using conjNormal_mem_procyclicClosure ((procyclicClosure_conjNormal_eq h h').ge (mem_procyclicClosure_self _)) e⁻¹

def lineNormalizer (y : X.Δ) : Subgroup X.E where
  carrier := {e | MulAut.conjNormal e y ∈ procyclicClosure y}
  one_mem' := by simpa using mem_procyclicClosure_self y
  mul_mem' {e _} h h' := by simpa using procyclicClosure_mono h (conjNormal_mem_procyclicClosure h' e)
  inv_mem' h := by simpa using inv_mul_mem (e' := 1) h (by simpa using mem_procyclicClosure_self y)

theorem isClosed_lineNormalizer (y : X.Δ) : IsClosed (lineNormalizer y : Set X.E) :=
  (isClosed_procyclicClosure y).preimage
    (continuous_induced_rng.2 (show Continuous fun e : X.E => e * y * e⁻¹ by fun_prop))

def classStabilizer (y : X.Δ) : Subgroup X.E := X.Δ ⊔ lineNormalizer y

theorem mem_classStabilizer {e : X.E} :
    e ∈ classStabilizer y ↔ ∃ d, MulAut.conjNormal e y ∈ procyclicClosure (d * y * d⁻¹) := by
  simp only [conjNormal_mem_procyclicClosure_conj, classStabilizer, Subgroup.mem_sup_of_normal_left]
  constructor
  · rintro ⟨d, hd, n, hn, rfl⟩
    exact ⟨⟨d, hd⟩, by rwa [inv_mul_cancel_left]⟩
  · exact fun ⟨d, hd⟩ => ⟨d, d.2, _, hd, mul_inv_cancel_left _ _⟩

theorem isClosed_classStabilizer (y : X.Δ) : IsClosed (classStabilizer y : Set X.E) := by
  rw [classStabilizer, Subgroup.normal_mul]
  exact (X.isClosed_Δ.isCompact.mul (isClosed_lineNormalizer y).isCompact).isClosed

theorem isOpen_classStabilizer {ι : Type} [Finite ι] (c : ι → X.Δ)
    (h : ∀ e : X.E, ∃ i d, MulAut.conjNormal e y ∈ procyclicClosure (d * c i * d⁻¹)) :
    IsOpen (classStabilizer y : Set X.E) := by
  simp only [conjNormal_mem_procyclicClosure_conj] at h
  choose i d h using h
  have hd (e : X.E) : (((d e : X.E)⁻¹ * e : X.E) : X.E ⧸ classStabilizer y) = e :=
    QuotientGroup.eq.2 (Subgroup.mem_sup_left (by simp [MonoidHom.mem_ker.1 (d e).2]))
  have : Finite (X.E ⧸ classStabilizer y) := .of_injective (fun q => i q.out) fun q q' hq => by
    rw [← q.out_eq', ← q'.out_eq']
    refine (hd _).symm.trans (.trans ?_ (hd _))
    exact QuotientGroup.eq.2 (Subgroup.mem_sup_right
      (inv_mul_mem (h _) ((show i q.out = i q'.out from hq) ▸ h _)))
  have := Subgroup.finiteIndex_of_finite_quotient (H := classStabilizer y)
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (isClosed_classStabilizer y)

theorem isPeriodic_iff_isOpen : X.IsPeriodic y ↔
    y ≠ 1 ∧ (y : X.E) ∉ X.cuspidal ∧ IsOpen (classStabilizer y : Set X.E) := by
  classical
  refine ⟨fun ⟨h1, h2, S, h⟩ => ⟨h1, h2, isOpen_classStabilizer (Subtype.val : S → _) fun e => ?_⟩,
    fun ⟨h1, h2, h⟩ => ⟨h1, h2, ?_⟩⟩
  · obtain ⟨z, hz, d, h⟩ := h e
    exact ⟨⟨z, hz⟩, d, h.le (mem_procyclicClosure_self _)⟩
  have := Subgroup.quotient_finite_of_isOpen _ h
  have := Fintype.ofFinite (X.E ⧸ classStabilizer y)
  refine ⟨Finset.univ.image fun q : X.E ⧸ classStabilizer y => MulAut.conjNormal q.out y,
    fun e => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (e : X.E ⧸ classStabilizer y)), ?_⟩⟩
  obtain ⟨d, hd⟩ := mem_classStabilizer.1
    (QuotientGroup.eq.1 (QuotientGroup.out_eq' (e : X.E ⧸ classStabilizer y)))
  generalize (e : X.E ⧸ classStabilizer y).out = r at hd ⊢
  refine ⟨MulAut.conjNormal r d, ?_⟩
  simpa [MulAut.conjNormal_val] using procyclicClosure_conjNormal_eq (y := y) (e := e) (e' := r * d)
    (by simpa [MulAut.conjNormal_val] using conjNormal_mem_procyclicClosure hd r) (mem_procyclicClosure_self _)

theorem isPeriodic_iff : X.IsPeriodic y ↔ y ≠ 1 ∧ (y : X.E) ∉ X.cuspidal ∧
    ∃ U : OpenSubgroup X.E, ∀ e ∈ U, ∃ d, MulAut.conjNormal e y ∈ procyclicClosure (d * y * d⁻¹) := by
  simp only [isPeriodic_iff_isOpen, ← mem_classStabilizer]
  exact and_congr_right' (and_congr_right'
    ⟨fun h => ⟨⟨_, h⟩, fun _ => id⟩, fun ⟨U, h⟩ => Subgroup.isOpen_mono h U.isOpen⟩)

theorem isPeriodic_of_forall_mem {ι : Type} [Finite ι] (c : ι → X.Δ) (h1 : y ≠ 1)
    (h2 : (y : X.E) ∉ X.cuspidal)
    (h : ∀ e : X.E, ∃ i d, MulAut.conjNormal e y ∈ procyclicClosure (d * c i * d⁻¹)) : X.IsPeriodic y :=
  isPeriodic_iff_isOpen.2 ⟨h1, h2, isOpen_classStabilizer c h⟩

theorem isPeriodic_of_mem (h : X.IsPeriodic y) {e : X.E} (hz : z ∈ procyclicClosure (MulAut.conjNormal e y))
    (h1 : z ≠ 1) (h2 : (z : X.E) ∉ X.cuspidal) : X.IsPeriodic z := by
  obtain ⟨S, h⟩ := h.finite
  refine isPeriodic_of_forall_mem (Subtype.val : S → _) h1 h2 fun e' => ?_
  obtain ⟨s, hs, d, h⟩ := h (e' * e)
  exact ⟨⟨s, hs⟩, d, h.le (by simpa using conjNormal_mem_procyclicClosure hz e')⟩

theorem conjNormal_mem_periodic (hX : X.IsHyperbolic) {p : ℕ} (h : y ∈ X.periodic p) (e : X.E) :
    MulAut.conjNormal e y ∈ X.periodic p :=
  ⟨h.1.map (MulAut.conjNormal (H := X.Δ) e).toMonoidHom (continuous_conjNormal e),
    isPeriodic_of_mem h.2 (mem_procyclicClosure_self _) (by simpa using h.2.ne_one) fun hc =>
      h.2.not_cuspidal (by simpa [mul_assoc] using hX.conj_mem e⁻¹ _ hc)⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
