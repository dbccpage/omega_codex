import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part05.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open Filter Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.CurveTowers.A.P (Su OrdinarySubgroupMapCondition M2c m2_c1 m2_ci cocycle_conj_eq_smul cocycle_pow_eq_one)
open scoped Classical
theorem cocycle_map_eq_one_of_generator_eq_one {Q X A : Type} [Group Q] [MulAction Q X] [CommGroup A] [IsMulTorsionFree A] (C : Subgroup Q) [nC : C.Normal] [fC : C.FiniteIndex] (hC : ∀ c ∈ C, ∀ x : X, c • x = x) (a b : Q) (T : Set (Q → X → A))
    (hT : ∀ F ∈ T, M2c F) (ex : ∀ α, ∃ F ∈ T, F a = α) (u : (X → A) →* A) (hu : ∀ F ∈ T, ∀ c ∈ C, u (F c) = 1) (F) (m : F ∈ T) (fa : F a = 1) : u (F b) = 1 := by
  have := C.fintypeQuotientOfFiniteIndex
  have f := hT F m
  obtain ⟨s, hs⟩ : ∃ s : X → A, s = ∏ h : Q ⧸ C, F h.out := ⟨_, rfl⟩
  have k : ∀ u : (X → A) →* A, (∀ F ∈ T, ∀ c ∈ C, u (F c) = 1) → ∀ g, u s = u (F g) ^ C.index * u fun x => s (g⁻¹ • x) := fun u hu g => by
    have e : (fun x => s (g⁻¹ • x)) = ∏ h : Q ⧸ C, fun x => F h.out (g⁻¹ • x) := by ext; simp [hs]
    rw [e, hs, map_prod, map_prod, Subgroup.index, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Equiv.prod_comp (Equiv.mulLeft (g : Q ⧸ C))]
    refine Finset.prod_congr rfl fun h _ => ?_
    have o : (g * h : Q ⧸ C).out * (g * h.out)⁻¹ ∈ C := (QuotientGroup.eq_one_iff _).1 (by simp)
    rw [← map_mul, ← one_mul (u (_ * _)), ← hu F m _ o, ← map_mul]
    refine congrArg u (funext fun x => ?_)
    rw [Pi.mul_apply, Pi.mul_apply, ← f]
    nth_rw 3 [← hC _ (inv_mem o) x]
    rw [← f, inv_mul_cancel_right]
    rfl
  have z : ∀ u : (X → A) →* A, (∀ F ∈ T, ∀ c ∈ C, u (F c) = 1) → u s = 1 := fun u hu => by
    obtain ⟨G, g, ga⟩ := ex s
    have : ∀ i : ℕ, u (G (a ^ i)) = u s ^ i := fun i => by
      induction i with
      | zero => rw [pow_zero, pow_zero, ← map_one u]; exact congrArg u (funext (m2_c1 (hT G g)))
      | succ i ih =>
        have e := k u hu (a ^ i)
        rw [show F (a ^ i) = 1 from funext (cocycle_pow_eq_one f fa i), map_one, one_pow, one_mul] at e
        rw [pow_succ (u s), ← ih, e, ← map_mul, ← ga]
        exact congrArg u (funext fun x => by rw [pow_succ, hT G g]; rfl)
    exact (pow_eq_one_iff_left fC.1).1 ((this _).symm.trans (hu G g _ (C.pow_index_mem a)))
  have e := k u hu b
  have e' : (u fun x => s (b⁻¹ • x)) = 1 := z (u.comp (MonoidHom.pi fun x => Pi.evalMonoidHom (fun _ => A) (b⁻¹ • x))) fun G g c o =>
    (congrArg u (funext fun x => (cocycle_conj_eq_smul (hT G g) (hC _ (inv_mem o) _)).symm)).trans (hu G g _ (by simpa using nC.conj_mem c o b))
  rw [z u hu, e', mul_one] at e
  exact (pow_eq_one_iff_left fC.1).1 e.symm
variable {p : ℕ} [Fact p.Prime]
section
variable {P : Type} [Group P] [TopologicalSpace P] [Pf P] {n : ℕ} {y : Fin (n + 2) → P} (h : A.IsFreeProPOn₂ p y)
include h
theorem exists_continuous_hom_map_basis {D : Type} [Group D] [TopologicalSpace D] [Pf D] (hD : CuspidalExtension.IsProPGroup₃ p D) (w : Fin (n + 2) → D) : ∃ f : P →ₜ* D, ∀ i, f (y i) = w i := by
  have H (V : OpenNormalSubgroup D) := haveI := finite_quotient_openNormalSubgroup V
    (h.2 _ (isPGroup_quotient_of_Pp hD V) fun i => QuotientGroup.mk' V.toSubgroup (w i)).exists
  choose t h0 h1 using H
  obtain ⟨f, hf⟩ := exists_lift_of_maps_to_finite_quotients (S := Set.range y) (A.mem_closed_subgroup_of_free_generators_mem h (Subgroup.closure (Set.range y)).topologicalClosure isClosed_closure fun i => subset_closure (Subgroup.subset_closure ⟨i, rfl⟩)) t h0 (by
    rintro _ ⟨i, rfl⟩
    exact ⟨_, fun V => congrFun (h1 V) i⟩)
  exact ⟨f, fun i => eq_of_forall_openNormal_quotient_eq fun V => (hf V _).trans (congrFun (h1 V) i)⟩
variable {X : Type} [MulAction P X] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul P X]
theorem exists_continuous_cocycle_basis_values (α : Fin (n + 2) → X → Multiplicative ℤ_[p]) : ∃ F : P → X → Multiplicative ℤ_[p], M2c F ∧ Continuous F ∧ ∀ i, F (y i) = α i := by
  have := (padicPowersInProPGroups_holds p).1
  have : Pf (X → Multiplicative ℤ_[p]) := {}
  let D := (X → Multiplicative ℤ_[p]) ⋊[mulAutArrow] P
  let q : D ≃ _ × _ := SemidirectProduct.equivProd
  let _ := q.topologicalSpace
  have c1 : Continuous fun e : D => e.left := q.homeomorph.continuous.fst
  have c2 : Continuous fun e : D => e.right := q.homeomorph.continuous.snd
  have c : Continuous fun z : P × (X → Multiplicative ℤ_[p]) => mulAutArrow z.1 z.2 := continuous_pi fun x =>
    (continuous_prod_of_discrete_right.2 fun y => continuous_apply y : Continuous fun w : (X → Multiplicative ℤ_[p]) × X => w.1 w.2).comp (continuous_snd.prodMk (continuous_fst.inv.smul continuous_const))
  have : Pf D :=
    { continuous_mul := continuous_induced_rng.2 ((c1.fst'.mul (c.comp (c2.fst'.prodMk c1.snd'))).prodMk (c2.fst'.mul c2.snd'))
      continuous_inv := continuous_induced_rng.2 ((c.comp (c2.inv.prodMk c1.inv)).prodMk c2.inv)
      toCompactSpace := q.homeomorph.symm.compactSpace
      toTotallyDisconnectedSpace := q.homeomorph.symm.totallyDisconnectedSpace }
  have pp : CuspidalExtension.IsProPGroup₃ p (X → Multiplicative ℤ_[p]) := Pp_of_pow_prime_pow_mem_nhds fun x O o => by
    have : Tendsto (fun k : ℕ => x ^ p ^ k) atTop (nhds 1) := tendsto_pi_nhds.2 fun i => by
      have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).2 dvd_rfl)).mul_const (x i).toAdd
      rw [zero_mul] at this
      exact ((continuous_ofAdd.tendsto _).comp this).congr fun k => toAdd.injective (by simp)
    exact (this.eventually o).exists
  obtain ⟨s, s1⟩ := exists_continuous_hom_map_basis h (D := D) (MarkedExtensions₂.proP_of_extension_of_proP ⟨SemidirectProduct.inl, continuous_induced_rng.2 (Continuous.prodMk_left _)⟩ ⟨SemidirectProduct.rightHom, c2⟩ h.1 pp
    SemidirectProduct.rightHom_surjective fun y => (SetLike.ext_iff.1 SemidirectProduct.range_inl_eq_ker_rightHom y).symm) fun i => ⟨α i, y i⟩
  have ts : ∀ x, (s x).right = x := A.mem_closed_subgroup_of_free_generators_mem h ((SemidirectProduct.rightHom.comp s.toMonoidHom).eqLocus (.id _)) (isClosed_eq (c2.comp s.continuous) continuous_id)
    fun i => congrArg SemidirectProduct.right (s1 i)
  refine ⟨fun x => (s x).left, fun g h x => ?_, c1.comp s.continuous, fun i => congrArg SemidirectProduct.left (s1 i)⟩
  simp only [map_mul]
  exact congrArg (fun k => (s g).left x * (s h).left (k⁻¹ • x)) (ts g)
variable {τ : P →* Multiplicative ℤ_[p]} (c : Continuous τ) (t0 : τ (y 0) = ofAdd 1) (t1 : ∀ i : Fin (n + 1), τ (y i.succ) = 1) {γ : P} (tγ : τ γ = 1)
include c t0 t1 tγ
theorem mem_open_normal_of_generators_mem (L : Subgroup P) [L.Normal] (o : IsOpen (L : Set P)) (m : ∀ i : Fin (n + 1), y i.succ ∈ L) : γ ∈ L := by
  have : DiscreteTopology (P ⧸ L) := QuotientGroup.discreteTopology o
  obtain ⟨s, hs⟩ := ((padicPowersInProPGroups_holds p).2.2 P h.1 (y 0)).exists
  have := A.mem_closed_subgroup_of_free_generators_mem h ((QuotientGroup.mk' L).eqLocus ((QuotientGroup.mk' L).comp (s.toMonoidHom.comp τ))) (isClosed_eq QuotientGroup.continuous_mk (QuotientGroup.continuous_mk.comp (s.continuous.comp c)))
    (Fin.cases (show QuotientGroup.mk' L _ = QuotientGroup.mk' L (s (τ _)) by rw [t0, hs]) fun i => show QuotientGroup.mk' L _ = QuotientGroup.mk' L (s (τ _)) by
      rw [t1, map_one, map_one]; exact (QuotientGroup.eq_one_iff _).2 (m i)) γ
  replace this : QuotientGroup.mk' L γ = QuotientGroup.mk' L (s (τ γ)) := this
  rw [tγ, map_one, map_one] at this
  exact (QuotientGroup.eq_one_iff _).1 this
theorem exists_cocycle_first_generator_detects_conj (C : Subgroup P) [nC : C.Normal] (o : IsOpen (C : Set P)) (hC : ∀ c ∈ C, ∀ x : X, c • x = x) (x : X) (n1 : γ⁻¹ • x ≠ x) :
    ∃ F : P → X → Multiplicative ℤ_[p], M2c F ∧ Continuous F ∧ (∀ i : Fin (n + 1), F (y i.succ) = 1) ∧ ∃ d ∈ C, τ d = 1 ∧ F d (γ⁻¹ • x) ≠ F d x := by
  by_contra! no
  have := C.quotient_finite_of_isOpen o
  have : C.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let T₀ : Set (P → X → Multiplicative ℤ_[p]) := {F | M2c F ∧ Continuous F ∧ ∀ i : Fin (n + 1), F (y i.succ) = 1}
  have ex : ∀ α, ∃ F ∈ T₀, F (y 0) = α := fun α => (exists_continuous_cocycle_basis_values h (Fin.cons α fun _ => 1)).imp fun F o => ⟨⟨o.1, o.2.1, fun i => o.2.2 i.succ⟩, o.2.2 0⟩
  let L : Subgroup P :=
    { carrier := {g | ∀ u : (X → Multiplicative ℤ_[p]) →* Multiplicative ℤ_[p], (∀ F ∈ T₀, ∀ d ∈ C, u (F d) = 1) → ∀ β : X → Multiplicative ℤ_[p], (u fun z => β (g⁻¹ • z)) = u β}
      one_mem' := fun u _ β => by simp
      mul_mem' := fun {g k} a b u v β => by
        rw [← b u v β, ← a u v fun z => β (k⁻¹ • z)]; simp only [mul_inv_rev, mul_smul]
      inv_mem' := fun {g} a u v β => by
        rw [← a u v]; simp }
  have : L.Normal := ⟨fun g a k u v β => by
    have := a (u.comp (MonoidHom.pi fun z => Pi.evalMonoidHom (fun _ => Multiplicative ℤ_[p]) (k⁻¹ • z))) (fun G g c o =>
      (congrArg u (funext fun x => (cocycle_conj_eq_smul g.1 (hC _ (inv_mem o) _)).symm)).trans (v G g _ (by simpa using nC.conj_mem c o k))) fun z => β (k • z)
    refine (congrArg u (funext fun z => ?_)).trans (this.trans (congrArg u (funext fun z => ?_)))
    · simp [mul_smul]
    · simp⟩
  have gL := mem_open_normal_of_generators_mem h c t0 t1 tγ L (Subgroup.isOpen_mono (H₁ := C) (fun g a u _ β => by simp only [hC _ (inv_mem a)]) o) fun i u v β => by
    obtain ⟨F, m, e⟩ := ex fun z => β ((y 0)⁻¹ • z) / β z
    have := cocycle_map_eq_one_of_generator_eq_one C hC (y 0) (y i.succ) {G | M2c G ∧ ∃ F ∈ T₀, ∀ d ∈ C, G d = F d} (fun _ => And.left) (fun α => (ex α).imp fun F o => ⟨⟨o.1.1, F, o.1, fun _ _ => rfl⟩, o.2⟩) u
      (fun G ⟨_, F, a, b⟩ d o => by rw [b d o, v F a d o]) (fun g z => F g z * (β z / β (g⁻¹ • z))) ⟨fun g k z => by
        simp only [m.1 g k, mul_inv_rev, mul_smul]
        rw [mul_mul_mul_comm, div_mul_div_cancel], F, m, fun d o => funext fun z => by simp [hC _ (inv_mem o)]⟩ (funext fun z => by simp [e])
    simp only [m.2.2, Pi.one_apply, one_mul] at this
    exact (div_eq_one.1 ((map_div u β _).symm.trans this)).symm
  let e := Pi.evalMonoidHom fun _ : X => Multiplicative ℤ_[p]
  have := gL (e x / e (γ⁻¹ • x) / (e (γ • x) / e x)) (fun F ⟨f, k, m⟩ d o => ?_) (Pi.mulSingle x (ofAdd 1))
  · have n2 : γ • x ≠ x := fun o => n1 (inv_smul_eq_iff.2 o.symm)
    have := congrArg toAdd this
    by_cases n3 : γ⁻¹ • γ⁻¹ • x = x <;> simp [e, n1, n2, n3] at this <;> norm_num at this
  have o1 : γ⁻¹ * d * γ ∈ C := by simpa using nC.conj_mem d o γ⁻¹
  have v := no F f k m _ (mul_mem o1 (inv_mem o)) (by simp)
  have j : ∀ y, F (γ⁻¹ * d * γ * d⁻¹) y = F d (γ • y) / F d y := fun y => by
    rw [f, hC _ (inv_mem o1), cocycle_conj_eq_smul f (hC _ (inv_mem o) _), div_eq_mul_inv, eq_inv_of_mul_eq_one_left (m2_ci f d y), hC d o]
  rw [j, j, smul_inv_smul] at v
  exact div_eq_one.2 v
end
theorem exists_isClassKillingSubgroup_cocycle_invariant {Y : Su p} {K H V : Subgroup Y.Q} (kH : K ≤ H) (hV : H ≤ V) {P X : Type} [Group P] [TopologicalSpace P] [MulAction P X] (φ : V →* P) (cφ : Continuous φ) {F : P → X → Multiplicative ℤ_[p]} (f : M2c F) (c : Continuous F)
    (x : X) (hx : ∀ d : V, d.1 ∈ H → (φ d)⁻¹ • x = x) (kK : ∀ d : V, d.1 ∈ K → F (φ d) x = 1) : ∃ E, IsClassKillingSubgroup K H E ∧ ∀ γ a : V, (∀ z : X, (φ a)⁻¹ • z = z) → E (γ * a * γ⁻¹) = E a → F (φ a) ((φ γ)⁻¹ • x) = F (φ a) x := by
  obtain ⟨E, e⟩ : ∃ E : Y.Q → ℤ_[p], ∀ d : V, E d = (F (φ d) x).toAdd := ⟨fun g => if m : g ∈ V then (F (φ ⟨g, m⟩) x).toAdd else 0, fun d => dif_pos d.2⟩
  refine ⟨E, ⟨kH, ⟨(continuousOn_iff_continuous_domRestrict.2 ((continuous_toAdd.comp ((continuous_apply x).comp (c.comp cφ))).congr fun d => (e d).symm)).mono hV, fun a m b o => ?_⟩,
    fun d m => (e ⟨d, hV (kH m)⟩).trans (by rw [kK _ m, toAdd_one])⟩, fun γ a m o => ?_⟩
  · refine (e (⟨a, hV m⟩ * ⟨b, hV o⟩)).trans ?_
    rw [map_mul, f, hx _ m, toAdd_mul, ← e, ← e]
  · have j := cocycle_conj_eq_smul f (g := (φ γ)⁻¹) (x := x) (m _)
    rw [inv_inv, ← map_inv, ← map_mul, ← map_mul, map_inv] at j
    rw [← j]
    exact toAdd.injective ((e _).symm.trans (o.trans (e a)))
theorem g9_of (bs : GenusOneAuxiliaryLemma) : G9 := by
  intro p _ Y r S l I P W H ra _ iU zi rd hH
  have fe := bs p Y r S l
  obtain ⟨fz, cq, -, kq, nO, bO, oU⟩ := P.fe
  have mH : ∀ d : P.O.toSubgroup, d.1 ∈ H ↔ P.q d ∈ W.toSubgroup := fun d => by rw [hH, mem_up_iff₂]; exact ⟨fun o => o.2, fun o => ⟨d.2, o⟩⟩
  have HO : H ≤ P.O.toSubgroup := hH ▸ Subgroup.map_subtype_le _
  have oH : IsOpen (H : Set Y.Q) := hH ▸ P.O.isOpen.isOpenMap_subtype_val _ (W.isOpen.preimage cq)
  have nt : l.N ≤ l.τ.ker.map l.U.toSubgroup.subtype := fun d m => ⟨⟨d, Kl_N_tau.1 m⟩, Kl_N_tau.2.2 _ m, rfl⟩
  have tk : ∀ b, l.τ.ker.map l.U.toSubgroup.subtype ≤ CharacterLevelSubgroup₂ l.τ b := fun b => Subgroup.map_mono (Subgroup.ker_le_comap _ _)
  have kH : l.K ≤ H ⊓ CharacterLevelSubgroup₂ l.τ 0 := le_inf (hH ▸ K_le_up P _) (layer_subgroup_le.trans (nt.trans (tk 0)))
  have := W.isNormal'
  obtain ⟨d₀, a₀, b₀, c₀⟩ := zi 0
  obtain ⟨d₁, a₁, b₁, c₁⟩ := zi 1
  refine ⟨fun b u m => ?_, ?_⟩
  · obtain ⟨d, i, o⟩ := ra (u⁻¹ * l.x 1 ^ (l.s ⟨u, m⟩).toAdd.appr l.k) ⟨⟨u, m⟩⁻¹ * l.x 1 ^ (l.s ⟨u, m⟩).toAdd.appr l.k, by
      show (l.s _).toAdd ∈ Ideal.span _
      rw [map_mul, map_inv, map_pow, l.cl.2.2.2.2.2.1]
      simpa [add_comm, sub_eq_add_neg] using neg_mem (PadicInt.appr_spec l.k (l.s ⟨u, m⟩).toAdd), rfl⟩
    have k : ∀ V : Subgroup Y.Q, l.N ≤ V → (l.x 1).1 ∈ V → u * d ∈ V := fun V a b => by
      simpa [mul_assoc] using mul_mem (pow_mem b ((l.s ⟨u, m⟩).toAdd.appr l.k)) (inv_mem (a o))
    have z : Subgroup.closure {P.z 0, P.z 1} ≤ ((I ⊓ l.τ.ker.map l.U.toSubgroup.subtype).subgroupOf P.O.toSubgroup).map P.q := (Subgroup.closure_le _).2 (by
      rintro _ (rfl | rfl)
      exacts [⟨d₀, ⟨a₀, b₀⟩, c₀⟩, ⟨d₁, ⟨a₁, b₁⟩, c₁⟩])
    obtain ⟨w, w1, _, ⟨g, g1, rfl⟩, e⟩ := (Subgroup.normal_mul W.toSubgroup _).le ((rd.ge.trans (sup_le_sup_left z _)) (Subgroup.mem_top (P.q ⟨_, k _ nO bO⟩)))
    refine ⟨g * d⁻¹, mul_mem g1.1 (inv_mem i), ?_⟩
    rw [mul_inv_rev, inv_inv, ← mul_assoc]
    exact ⟨(mH (⟨_, k _ nO bO⟩ * g⁻¹)).2 (by rw [map_mul, map_inv, ← e]; simpa using w1), tk b (mul_mem (k _ nt ⟨l.x 1, l.cl.2.2.2.1, rfl⟩) (inv_mem g1.2))⟩
  rintro J hJ γ gJ gH
  have fi : ∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → V.FiniteIndex := fun V o => have := V.quotient_finite_of_isOpen o; Subgroup.finiteIndex_of_finite_quotient
  have := fi H oH
  by_contra! no
  replace no : ∀ E, IsClassKillingSubgroup l.K (H ⊓ CharacterLevelSubgroup₂ l.τ 0) E → ∀ a ∈ J, a ∈ H.normalCore → E (γ * a * γ⁻¹) = E a := fun E e a m o => no 0 E a m e fun d _ => o d
  by_cases gO : γ ∈ P.O.toSubgroup
  · have : Pf P.P := {}
    have : DiscreteTopology (P.P ⧸ W.toSubgroup) := QuotientGroup.discreteTopology W.isOpen
    let φ : ↥(J ⊓ P.O.toSubgroup) →* P.P := P.q.comp (Subgroup.inclusion inf_le_right)
    let _ := MulAction.compHom (P.P ⧸ W.toSubgroup) φ
    have hW : ∀ c : P.O.toSubgroup, c.1 ∈ H → ∀ x : P.P ⧸ W.toSubgroup, P.q c • x = x := fun c o => QuotientGroup.mk_surjective.forall.2 fun x => by
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 ((mH c).1 o), one_mul]
    obtain ⟨x, hx⟩ : ∃ x : P.P ⧸ W.toSubgroup, ∀ g : P.P, g⁻¹ • x = x ↔ g ∈ W.toSubgroup := ⟨(1 : P.P), fun g => QuotientGroup.eq.trans (by simp)⟩
    let e := Pi.evalMonoidHom fun _ : P.P ⧸ W.toSubgroup => Multiplicative ℤ_[p]
    have := A.P.functional_eq_one_of_trivial_on_cocycles (H.normalCore.subgroupOf (J ⊓ P.O.toSubgroup)) (fun c o => hW _ (H.normalCore_le o)) ⟨d₀, hJ.ge ⟨a₀, b₀⟩, d₀.2⟩ ⟨d₁, hJ.ge ⟨a₁, b₁⟩, d₁.2⟩
      {G | ∃ F : P.P → P.P ⧸ W.toSubgroup → Multiplicative ℤ_[p], M2c F ∧ Continuous F ∧ F ∘ φ = G} (by
        rintro _ ⟨F, f, -, rfl⟩ g k z
        show F (φ _) z = F (φ g) z * F (φ k) (φ g⁻¹ • z)
        rw [map_mul, map_inv, f])
      (fun α β => by
        obtain ⟨F, f, c, v⟩ := exists_continuous_cocycle_basis_values fz (Fin.cons α (Fin.cons β fun _ => 1))
        exact ⟨_, ⟨F, f, c, rfl⟩, (congrArg F c₀).trans (v 0), (congrArg F c₁).trans (v 1)⟩) (e ((P.q ⟨γ, gO⟩)⁻¹ • x) / e x) (by
        rintro _ ⟨F, f, c, rfl⟩ d o
        obtain ⟨E, g, k⟩ := exists_isClassKillingSubgroup_cocycle_invariant kH (inf_le_left.trans HO) P.q cq f c x (fun d m => (hx _).2 ((mH d).1 m.1)) fun d m => by
          rw [show P.q d = 1 from (Subgroup.mem_map_iff_mem Subtype.val_injective).1 (kq.ge m), m2_c1 f]
        exact div_eq_one.2 (k ⟨γ, gO⟩ ⟨d, d.2.2⟩ (fun z => inv_smul_eq_iff.2 (hW ⟨d, d.2.2⟩ (H.normalCore_le o) z).symm) (no E g d d.2.1 o))) (Pi.mulSingle x (ofAdd 1))
    have n1 := mt (fun o => (mH ⟨γ, gO⟩).2 ((hx _).1 o)) gH
    have := congrArg toAdd this
    simp [e, n1] at this
  have : CompactSpace l.U.toSubgroup := isCompact_iff_compactSpace.1 l.U.isClosed.isCompact
  have : Pf l.U.toSubgroup := {}
  obtain ⟨gI, γ, tγ, rfl⟩ := hJ.le gJ
  let O := P.O.toSubgroup.subgroupOf l.U.toSubgroup
  have : DiscreteTopology (l.U.toSubgroup ⧸ O) := QuotientGroup.discreteTopology (P.O.isOpen.preimage continuous_subtype_val)
  have hC : ∀ c ∈ O.normalCore, ∀ x : l.U.toSubgroup ⧸ O, c • x = x := fun c o x => by
    rw [Subgroup.normalCore_eq_ker] at o
    exact Equiv.congr_fun o x
  obtain ⟨x, hx⟩ : ∃ x : l.U.toSubgroup ⧸ O, ∀ g : l.U.toSubgroup, g⁻¹ • x = x ↔ g ∈ O := ⟨(1 : l.U.toSubgroup), fun g => QuotientGroup.eq.trans (by simp)⟩
  have oV : IsOpen (H ⊓ CharacterLevelSubgroup₂ l.s l.k : Subgroup Y.Q).carrier := oH.inter (isOpen_Lk l.cl.2.1 _)
  have := fi _ oV
  have cO : ∀ c : l.U.toSubgroup, c.1 ∈ (H ⊓ CharacterLevelSubgroup₂ l.s l.k).normalCore → c ∈ O.normalCore := fun c o q => HO (o q).1
  obtain ⟨F, f, c, v, d, o, td, ne⟩ := exists_cocycle_first_generator_detects_conj fe l.cl.1 l.cl.2.2.1 (Fin.cases l.cl.2.2.2.1 fun m => by
      obtain ⟨d, e, h, -⟩ := l.cl.2.2.2.2.2.2 (l.G m.succ).1 (l.G m.succ).2
      rw [Subtype.ext ((l.cs.1 m).trans e.symm), h]) tγ ((H ⊓ CharacterLevelSubgroup₂ l.s l.k).normalCore.subgroupOf l.U.toSubgroup)
    ((Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ oV))).preimage continuous_subtype_val) (fun c o => hC c (cO c o)) x (mt (hx γ).1 gO)
  have nC : ∀ k : l.U.toSubgroup, k.1 ∈ l.N → k ∈ O.normalCore := fun k m q => nO (conj_mem_normal_closure_powers _ _ q.2 m)
  let K : Subgroup l.U.toSubgroup := ⟨⟨⟨{k | k.1 ∈ l.N ∧ F k = 1}, fun {k j} a b => ⟨mul_mem a.1 b.1, funext fun y => by rw [f, a.2, b.2]; simp⟩⟩, one_mem l.N, funext (m2_c1 f)⟩,
    fun {k} u => ⟨inv_mem u.1, funext fun y => by simpa [u.2] using m2_ci f k y⟩⟩
  have : K.Normal := ⟨fun k u g => ⟨conj_mem_normal_closure_powers _ _ g.2 u.1, funext fun y => by simpa [u.2] using cocycle_conj_eq_smul f (g := g⁻¹) (x := y) (hC _ (inv_mem (nC k u.1)) _)⟩⟩
  have kK : l.N ≤ K.map l.U.toSubgroup.subtype := Subgroup.topologicalClosure_minimal _ (Subgroup.map_mono (Subgroup.normalClosure_le_normal (by
    rintro _ ⟨i, rfl⟩
    refine ⟨Subgroup.le_topologicalClosure _ ⟨_, Subgroup.subset_normalClosure ⟨i, rfl⟩, rfl⟩, funext ?_⟩
    exact Fin.cases (fun z => (congrArg (F · z) (pow_zero _)).trans (m2_c1 f z)) (fun i => cocycle_pow_eq_one f (v i) _) i)))
    (l.U.isClosed.isClosedMap_subtype_val _ (((lt_cl _ _).preimage continuous_subtype_val).inter (isClosed_eq c continuous_const)))
  replace kK : ∀ k : l.U.toSubgroup, k.1 ∈ l.N → F k = 1 := fun k m => ((Subgroup.mem_map_iff_mem Subtype.val_injective).1 (kK m)).2
  obtain ⟨E, g, k⟩ := exists_isClassKillingSubgroup_cocycle_invariant kH (inf_le_left.trans (HO.trans oU)) (.id _) continuous_id f c x (fun d m => (hx _).2 (HO m.1)) fun d m => congrFun (kK d (layer_subgroup_le m)) x
  obtain ⟨a, aI, aN⟩ := ra d (Subgroup.normalCore_le _ o).2
  lift a to l.U.toSubgroup using iU aI
  have aC : a ∈ O.normalCore := by simpa using mul_mem (cO d o) (inv_mem (nC (a⁻¹ * d) aN))
  have ad : ∀ z, F d z = F a z := fun z => by rw [← mul_inv_cancel_left a d, f, kK (a⁻¹ * d) aN, Pi.one_apply, mul_one]
  have pw : ∀ (i : ℕ) z, F (a ^ i) z = F a z ^ i := fun i z => by
    induction i with
    | zero => rw [pow_zero, pow_zero, m2_c1 f]
    | succ i ih => rw [pow_succ', f, hC _ (inv_mem aC), ih, pow_succ']
  have aJ : a.1 ∈ J := hJ.ge ⟨aI, by simpa using mul_mem (show d.1 ∈ l.τ.ker.map l.U.toSubgroup.subtype from ⟨d, td, rfl⟩) (inv_mem (nt aN))⟩
  have := k γ (a ^ H.normalCore.index) (hC _ (inv_mem (pow_mem aC _))) (no E g _ (pow_mem aJ _) (H.normalCore.pow_index_mem _))
  rw [MonoidHom.id_apply, MonoidHom.id_apply, pw, pw, pow_left_inj Subgroup.FiniteIndex.index_ne_zero, ← ad, ← ad] at this
  exact ne this
end ProPGrothendieck.CurveTowers.T.B
