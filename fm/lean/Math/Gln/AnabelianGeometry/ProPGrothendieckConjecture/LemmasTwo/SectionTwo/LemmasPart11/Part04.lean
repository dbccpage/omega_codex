import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart11.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart11.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart13.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions MulAut ProPGrothendieck.IR
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.L0 (Qb)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] {X : Mx (cy p K Ω) g n P E} {ι : Ω →+* Qb p} (Y : LocalTripod X ι) (a : P)
def TripodConjugateCondition : Prop := AbsoluteGenusZero.IsFreeProPOn p ⊤ ![a, Y.i (Y.c 1)] ∧ Y.i (Y.c 0) = a * (Y.i (Y.c 1))⁻¹ * a⁻¹ ∧ ∀ y, y ∈ ⋃₀ CuspGroups₄ X.S ↔ ∃ t, IsConj (Y.i (Y.T.c 2 t)) y
def GaloisTripodCompatibility (σ : padicAbsGaloisGroup p) (e : E) (d : Y.D) : Prop := (e, σ) ∈ PairsOverPlace X.π.toMonoidHom ι ∧ ActionSetCondition X e (Set.range Y.i) ∧ ActionSendsTo X e a (a * Y.i d) ∧ ∀ k, ∃ y, ActionSendsTo X e (Y.i (Y.c k)) (Y.i y) ∧ IsConj (Y.T.c k (ofAdd (cy p K Ω (X.π e) : ℤ_[p]))) y
def LocalActionShape : Prop := ForallLocalTripods fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y => ∀ a, TripodConjugateCondition Y a → ∀ᶠ σ in 𝓝 1, ∃ e d, GaloisTripodCompatibility Y a σ e d
variable [Pf P] [Pf E]
def LocalTripod.cj (q : P) : LocalTripod X ι where
  D := Y.D
  T := Y.T
  i := ⟨(conj q).toMonoidHom.comp Y.i.toMonoidHom, show Continuous fun d => q * Y.i d * q⁻¹ by fun_prop⟩
  inj := (conj q).injective.comp Y.inj
  lc := show IsLocalCurveAction X ι (CuspGroups₄ Y.T) fun d => q * Y.i d * q⁻¹ by
    obtain ⟨N, κ, c, s, o, k, w, L, f, m⟩ := Y.lc
    let φ := conj ((X.j q)⁻¹, (1 : padicAbsGaloisGroup p))
    have πq : X.π (X.j q) = 1 := (X.ex _).2 ⟨q, rfl⟩
    have f2 : ∀ z, (φ z).2 = z.2 := by simp [φ]
    have su : ∀ z : N, ∃ z' : N.comap φ.toMonoidHom, φ.toMonoidHom.subgroupComap N z' = z ∧ z'.1.2 = z.1.2 := fun z => ⟨⟨φ⁻¹ z, by simp [Subgroup.mem_comap]⟩, Subtype.ext (φ.apply_symm_apply _), by simp [φ]⟩
    refine ⟨N.comap φ.toMonoidHom, κ.comp (φ.toMonoidHom.subgroupComap N), c.preimage ((continuous_const.mul continuous_id).mul continuous_const), fun z h y => by simpa [φ, πq] using s h y, ?_, fun z => ?_, fun z d => ?_, L, f, ?_⟩
    · convert o using 1
      exact Set.ext fun σ => ⟨fun ⟨z, h, e⟩ => ⟨_, h, (f2 z).trans e⟩, fun ⟨z, h, e⟩ => (su ⟨z, h⟩).elim fun z' u => ⟨_, z'.2, u.2.trans e⟩⟩
    · rw [← f2]
      exact (k (φ z)).trans (exists_congr fun d => φ.eq_symm_apply.symm.trans (by simp [φ]))
    · rw [map_mul, map_mul, MonoidHom.comp_apply, w, show (φ.toMonoidHom.subgroupComap N z).1 = φ z from rfl]; simp [φ, mul_assoc]
    convert m using 3
    exact ⟨fun ⟨z, _, u, v⟩ => ⟨_, trivial, u.trans (congrArg _ (f2 _).symm), v⟩, fun ⟨z, _, u, v⟩ => (su z).elim fun z' t => ⟨z', trivial, u.trans (congrArg _ t.2.symm), v.trans (congrArg (fun z => ⇑(κ z)) t.1.symm)⟩⟩
  nm r h := (Y.nm (q⁻¹ * r * q) fun d => (h d).imp fun d' (e : q * Y.i d' * q⁻¹ = r * (q * Y.i d * q⁻¹) * r⁻¹) => by rw [mul_inv_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq] at e; rw [e]; group).imp
    fun d e => show q * Y.i d * q⁻¹ = r by rw [e]; group
variable {Y a}
theorem tripodConjugateCondition_conj_zpow (h : TripodConjugateCondition Y a) (k : ℤ) : TripodConjugateCondition (Y.cj (a ^ k)) a := by
  refine ⟨⟨fun _ => trivial, fun D _ _ d v => ?_⟩, show _ * Y.i (Y.c 0) * _ = a * (_ * Y.i (Y.c 1) * _)⁻¹ * a⁻¹ by rw [h.2.1]; group, fun y => (h.2.2 y).trans (exists_congr fun t =>
    have c : IsConj (Y.i (Y.T.c 2 t)) _ := isConj_iff.2 ⟨a ^ k, rfl⟩; ⟨c.symm.trans, c.trans⟩)⟩
  have cn : ∀ r : P, Continuous (conjNormal (H := ⊤) r) := fun r => Continuous.subtype_mk (show Continuous fun x : (⊤ : Subgroup P) => r * x * r⁻¹ by fun_prop) _
  have e : ∀ i, ![a, (Y.cj (a ^ k)).i ((Y.cj (a ^ k)).c 1)] i = a ^ k * ![a, Y.i (Y.c 1)] i * (a ^ k)⁻¹ := Fin.forall_fin_two.2 ⟨show a = _ * a * _ by group, rfl⟩
  simp only [e]
  generalize a ^ k = r
  obtain ⟨t, ⟨b, c⟩, u⟩ := h.1.2 D d v
  exact ⟨t.comp (conjNormal r⁻¹).toMonoidHom, ⟨b.comp_continuous (cn _), fun i y o => c i _ (by simp [o, mul_assoc])⟩, fun s o => by
    rw [← u (s.comp (conjNormal r).toMonoidHom) ⟨o.1.comp_continuous (cn _), fun i y w => o.2 i _ (by simp [w])⟩]; ext; simp⟩
variable (Y a) in
def eS (N : ℕ) : Finset P := (Finset.Icc 1 N ×ˢ Finset.univ).image fun z : ℕ × Fin 2 => a ^ z.1 * Y.i (kc Y.T z.2) * (a ^ z.1)⁻¹
variable (Y a) in
def eR (N : ℕ) : Subgroup P := (Subgroup.closure (eS Y a N : Set P)).topologicalClosure
omit [Pf E] in
theorem e1_le {N} {H : Subgroup P} (c : IsClosed (H : Set P)) (m : ∀ k, 1 ≤ k → k ≤ N → ∀ j, a ^ k * Y.i (kc Y.T j) * (a ^ k)⁻¹ ∈ H) : eR Y a N ≤ H :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 (by simp only [eS, Finset.coe_image]; rintro _ ⟨z, o, rfl⟩; simp at o; exact m _ o.1 o.2 _)) c
omit [Pf E] in
theorem e1_mem {N k} (u : 1 ≤ k) (v : k ≤ N) (d) : a ^ k * Y.i d * (a ^ k)⁻¹ ∈ eR Y a N := mem_closed_subgroup_of_tripod_marks_mem Y.T ((eR Y a N).comap ((conj (a ^ k)).toMonoidHom.comp Y.i.toMonoidHom))
  ((Subgroup.isClosed_topologicalClosure _).preimage (show Continuous fun d => a ^ k * Y.i d * (a ^ k)⁻¹ by fun_prop)) (fun j => subset_closure (Subgroup.subset_closure (Finset.mem_image.2 ⟨(k, j), by simp [u, v], rfl⟩))) d
theorem actionSetCondition_of_range {e d} (u : ActionSetCondition X e (Set.range Y.i)) (v : ActionSendsTo X e a (a * Y.i d)) (N) : ActionSetCondition X e (eR Y a N) := by
  have key : ∀ e d, ActionSetCondition X e (Set.range Y.i) → ActionSendsTo X e a (a * Y.i d) → eR Y a N ≤ (eR Y a N).comap (KernelConj X e).toMonoidHom := fun e d u v =>
    e1_le ((Subgroup.isClosed_topologicalClosure _).preimage (continuous_kernelConj_apply X continuous_const continuous_id)) fun k k1 k2 j => by
      have : ∀ k ≤ N, KernelConj X e (a ^ k) * (a ^ k)⁻¹ ∈ eR Y a N := fun k => k.rec (by simp) fun k q o => by
        convert mul_mem (q (Nat.le_of_succ_le o)) (e1_mem k.succ_pos o d) using 1
        rw [pow_succ, map_mul, ← conj_relation_iff_eq_action_apply.1 v]; group
      obtain ⟨y, o⟩ := (nm_iff_forall_mem_iff.1 u _).1 ⟨kc Y.T j, rfl⟩
      exact Subgroup.mem_comap.2 (Set.mem_of_eq_of_mem (by simp [o, mul_assoc]) (mul_mem (mul_mem (this k k2) (e1_mem k1 k2 y)) (inv_mem (this k k2))))
  have u' : ActionSetCondition X e⁻¹ (Set.range Y.i) := nm_iff_forall_mem_iff.2 fun x => by rw [nm_iff_forall_mem_iff.1 u (KernelConj X e⁻¹ x)]; simp
  obtain ⟨y, o⟩ := (nm_iff_forall_mem_iff.1 u' _).1 ⟨d⁻¹, rfl⟩
  exact nm_iff_forall_mem_iff.2 fun x => ⟨fun m => key e d u v m, fun m => by simpa [Subgroup.mem_comap] using key e⁻¹ y u' (conj_relation_iff_eq_action_apply.2 ((KernelConj X e).injective (by simp [o, ← conj_relation_iff_eq_action_apply.1 v]))) m⟩
omit [Pf E] in
theorem e1_ex (h : TripodConjugateCondition Y a) {M : Type} [Group M] [TopologicalSpace M] [T2Space M] {s t : P →* M} (u : Continuous s) (v : Continuous t) (b : s a = t a) (c : s (Y.i (Y.c 1)) = t (Y.i (Y.c 1))) (y) : s y = t y :=
  mem_closed_subgroup_of_basis_mem₂ (fun N o _ => X.S.pro ⟨N, o⟩) (free_basis_of_isFreeProPOn_top h.1) (s.eqLocus t) (isClosed_eq u v) (Fin.forall_fin_two.2 ⟨b, c⟩) y
omit [Pf E] [Pf P] in
theorem e1_D (h : TripodConjugateCondition Y a) {M : Type} [Group M] [TopologicalSpace M] [T2Space M] {s : P →* M} (u : Continuous s) (c : s (Y.i (Y.c 1)) = 1) (d) : s (Y.i d) = 1 :=
  DFunLike.congr_fun (continuous_hom_ext_kc Y.T (s := s.comp Y.i.toMonoidHom) (t := 1) (u.comp Y.i.continuous) continuous_const (Fin.forall_fin_two.2 ⟨(congrArg s h.2.1).trans (by simp [c]), c⟩)) d
theorem hom_invariant_of_kills_mark (h : TripodConjugateCondition Y a) {M : Type} [Group M] [TopologicalSpace M] [T2Space M] {s : P →* M} (u : Continuous s) (c : s (Y.i (Y.c 1)) = 1) {σ e d} (o : GaloisTripodCompatibility Y a σ e d) (y) : s (KernelConj X e y) = s y :=
  e1_ex h (s := s.comp (KernelConj X e).toMonoidHom) (u.comp (continuous_kernelConj_apply X continuous_const continuous_id)) u ((congrArg s (conj_relation_iff_eq_action_apply.1 o.2.2.1).symm).trans (by simp [e1_D h u c]))
    ((o.2.2.2 1).elim fun _ w => (congrArg s (conj_relation_iff_eq_action_apply.1 w.1).symm).trans ((e1_D h u c _).trans c.symm)) y
theorem exists_inertia_moving_kummer_root [IsAlgClosure K Ω] (ku : TwoKummerClasses) (p2 : p ≠ 2) (h : TripodConjugateCondition Y a) (el : ∀ᶠ σ in 𝓝 1, ∃ e d, GaloisTripodCompatibility Y a σ e d) {τ : P →* Multiplicative ℤ_[p]} (cτ : Continuous τ) (τa : τ a = 1) : ∃ᶠ σ in 𝓝 1, (∃ e d, GaloisTripodCompatibility Y a σ e d ∧ τ (Y.i d) = 1 ∧ cy p K Ω (X.π e) = 1) ∧
    (∀ c, ‖c‖ ≤ 1 → ‖σ c - c‖ < 1) ∧ (∀ m w, w ^ p ^ m = 1 → σ w = w) ∧ ∃ (m : ℕ) (w : Qb p) (c : ℚ), w ^ p ^ m = c ∧ σ w ≠ w := frequently_iff.2 fun {W} w => by
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  have : CharZero Ω := ι.charZero
  obtain ⟨U, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 (inter_mem w el))
  obtain ⟨I, i⟩ : ∃ I : Subgroup (padicAbsGaloisGroup p), ∀ σ, σ ∈ I ↔ σ ∈ U.toOpenSubgroup ∧ (∀ c, ‖c‖ ≤ 1 → ‖σ c - c‖ < 1) ∧ ∀ m w, w ^ p ^ m = 1 → σ w = w :=
    ⟨U.toSubgroup ⊓ (padicInertiaSubgroup p ⊓ ⨅ (m) (w : Qb p) (_ : w ^ p ^ m = 1), MulAction.stabilizer (padicAbsGaloisGroup p) w), fun σ => and_congr_right' (and_congr (ProPGrothendieck.mem_padicInertiaSubgroup_iff σ) (by simp only [SetLike.mem_coe, Subgroup.mem_toSubmonoid, Subgroup.mem_iInf]; rfl))⟩
  choose e d he using fun σ : I => (interior_subset (u ((i σ).1 σ.2).1)).2
  have c1 : ∀ σ, cy p K Ω (X.π (e σ)) = 1 := fun σ => Units.ext (PadicInt.ext_of_toZModPow.1 fun m => by
    obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ m)
    have := (cyclotomicCharacter.spec p (MulSemiringAction.toRingAut _ Ω (X.π (e σ))) ζ z.pow_eq_one).symm.trans ((ι.injective (((he σ).1 ζ).trans (((i σ).1 σ.2).2.2 m _ (by rw [← map_pow, z.pow_eq_one, map_one])))).trans (pow_one ζ).symm)
    rw [(z.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← z.eq_orderOf, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] at this
    exact this.trans (by simp))
  have un : ∀ (σ : I) x, (x, σ.1) ∈ PairsOverPlace X.π.toMonoidHom ι → τ (KernelConj X (e σ) a) = τ (KernelConj X x a) := fun σ x o => by
    obtain ⟨q, hq⟩ := (X.ex (e σ * x⁻¹)).1 (by rw [map_mul, map_inv, mul_inv_eq_one]; exact AlgEquiv.ext fun y => ι.injective (((he σ).1 y).trans (o y).symm))
    rw [← eq_mul_inv_iff_mul_eq.1 hq, map_mul, kernelConj_j_eq_conj]; simp
  have fD : ∀ σ y, τ (KernelConj X (e σ) (Y.i y)) = τ (Y.i y) := fun σ => DFunLike.congr_fun (continuous_hom_ext_kc Y.T (s := (τ.comp (KernelConj X (e σ)).toMonoidHom).comp Y.i.toMonoidHom) (t := τ.comp Y.i.toMonoidHom)
    (cτ.comp (continuous_kernelConj_apply X continuous_const Y.i.continuous)) (cτ.comp Y.i.continuous) fun k => ((he σ).2.2.2 k.castSucc).elim fun y o => (congrArg τ (conj_relation_iff_eq_action_apply.1 o.1).symm).trans
      (isConj_iff_eq.1 ((τ.comp Y.i.toMonoidHom).map_isConj (by simpa [c1] using o.2))).symm)
  have ta : ∀ σ, τ (KernelConj X (e σ) a) = τ (Y.i (d σ)) := fun σ => by rw [← conj_relation_iff_eq_action_apply.1 (he σ).2.2.1, map_mul, τa, one_mul]
  obtain ⟨σ, k, o⟩ := ku p U.toOpenSubgroup I (.mk' (fun σ => τ (KernelConj X (e σ) a)) fun σ σ' => by
      rw [un (σ * σ') (e σ * e σ') fun y => (congrArg ι (DFunLike.congr_fun (map_mul X.π _ _) y)).trans (((he σ).1 _).trans (congrArg σ.1 ((he σ').1 y))), map_mul, MulAut.mul_apply, ta σ', ← conj_relation_iff_eq_action_apply.1 (he σ').2.2.1, map_mul, map_mul, fD]) p2 i
    (continuous_iff_isClosed.2 fun C c => by
      have cP : IsClosed (PairsOverPlace X.π.toMonoidHom ι) := by
        rw [PairsOverPlace, Set.setOf_forall]
        exact isClosed_iInter fun y => ((((CurveTowers.e1_gal y).comp_continuous (X.π.continuous.comp continuous_fst)).comp₂ ((CurveTowers.e1_gal (ι y)).comp_continuous continuous_snd) fun s t => ι s = t).isClosed_fiber True) |> fun o => by simpa using o
      convert ((cP.inter (c.preimage (cτ.comp (continuous_kernelConj_apply X continuous_fst (continuous_const (y := a)))))).isCompact.image continuous_snd).isClosed.preimage (continuous_subtype_val (p := (· ∈ I))) using 1
      exact Set.ext fun σ => ⟨fun m => ⟨(e σ, σ), ⟨(he σ).1, m⟩, rfl⟩, fun ⟨z, m, w⟩ => show τ _ ∈ C from un σ z.1 (w ▸ m.1) ▸ m.2⟩)
  exact ⟨σ, (interior_subset (u ((i σ).1 σ.2).1)).1, ⟨_, _, he σ, (ta σ).symm.trans k, c1 σ⟩, ((i σ).1 σ.2).2.1, ((i σ).1 σ.2).2.2, o⟩
end ProPGrothendieck.MotivicMarkedExtensions.G
