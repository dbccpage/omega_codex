import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ultrapowers.CompletedUltrapower
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
noncomputable section
namespace ArtinSoluble
open Filter Topology
variable {p : ℕ}

theorem GaloisSeq.exists_core {V : ℕ → Subgroup GQ} (B B' n : ℕ) (N : Subgroup GQ) (hn : N.Normal)
    (hN : IsOpen (N : Set GQ)) (h : ∀ᶠ m in NatHyperfilter, IsOpen (V m : Set GQ) ∧ (V m).index ≤ B ∧
      (∃ T : Finset ℕ, T.card ≤ B' ∧ ∀ v : QPlace, v.char ∉ T → v.I ≤ V m) ∧ ∀ g ∈ N, g ^ p ^ n ∈ V m) :
    ∃ M : GaloisSeq p, ∀ᶠ m in NatHyperfilter, M.U m ≤ V m := by
  classical
  have key : ∀ {P : ℕ → Prop}, (∀ᶠ m in NatHyperfilter, P m) → ∃ j : ℕ → ℕ, (∀ m, P (j m)) ∧ ∀ᶠ m in NatHyperfilter, j m = m := fun {P} h =>
    let ⟨a, ha⟩ := h.exists
    ⟨fun m => if P m then m else a, fun m => by dsimp only; split_ifs <;> assumption, h.mono fun m h => if_pos h⟩
  obtain ⟨j, h, e⟩ := key h
  have := fun m => (V (j m)).quotient_finite_of_isOpen (h m).1
  have : ∀ m, (V (j m)).FiniteIndex := fun m => Subgroup.finiteIndex_of_finite_quotient
  refine ⟨⟨fun m => (V (j m)).normalCore, inferInstance, fun m => ?_, ⟨B.factorial, fun m => ?_⟩, ⟨B', fun m => ?_⟩,
    N, hN, fun m g hg => ⟨n, fun b => ?_⟩⟩, e.mono fun m e => by dsimp only; rw [e]; exact Subgroup.normalCore_le _⟩
  · exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ (h m).1))
  · rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker]
    exact (Subgroup.card_le_card_group _).trans (Nat.card_perm.le.trans (Nat.factorial_le (h m).2.1))
  · exact (h m).2.2.1.imp fun T hT => ⟨hT.1, fun v hv x hx b =>
      hT.2 (b • v) (by simpa using hv) (by simpa [QPlace.mem_I_smul, mul_assoc] using hx)⟩
  · rw [← conj_pow]; exact (h m).2.2.2 _ (hn.conj_mem g hg b)

structure FixedSeq (K : LimitField p) (S : Set (Place p)) where
  stableS : IsStable K S
  K' : ℕ → LimitField p
  S' : ℕ → Set (Place p)
  fixed : ∀ m, IsFixedField (K' m).toSubgroup
  stable : ∀ m, IsStable (K' m) (S' m)
  bdd : ∃ B, ∀ m, ∃ T : Finset ℕ, T.card ≤ B ∧ ∀ w ∈ S' m, ∃ ℓ ∈ T, Germ.const ℓ = w.char
  field : ∀ s, ofSeq p s ∈ K.toSubgroup ↔ ∀ᶠ m in NatHyperfilter, ofAbsGaloisRat p (s m) ∈ (K' m).toSubgroup
  set : ∀ v, Place.ofSeq p v ∈ S ↔ ∀ᶠ m in NatHyperfilter, Place.ofQ p (v m) ∈ S' m

namespace FixedSeq
variable {K L : LimitField p} {S T : Set (Place p)}

theorem ofAbsGaloisRat_mem {H : Subgroup (𝔾 p)} (h : IsFixedField H) {g : 𝔾 p} : ofAbsGaloisRat p (toAbsoluteGalois p g) ∈ H ↔ g ∈ H := by
  rw [← H.mul_mem_cancel_right (h ((ofAbsGaloisRat p (toAbsoluteGalois p g))⁻¹ * g) (by simp)), mul_inv_cancel_left]
theorem comap_comap {H : Subgroup (𝔾 p)} (h : IsFixedField H) : (H.comap (ofAbsGaloisRat p)).comap (toAbsoluteGalois p).toMonoidHom = H :=
  Subgroup.ext fun _ => ofAbsGaloisRat_mem h
theorem index_comap {H : Subgroup (𝔾 p)} (h : IsFixedField H) : (H.comap (ofAbsGaloisRat p)).index = H.index := by
  rw [← Subgroup.index_comap_of_surjective _ (f := (toAbsoluteGalois p).toMonoidHom) toAbsGaloisRat_surjective, comap_comap h]
theorem isOpen_comap (h : IsFixedField K.toSubgroup) : IsOpen (K.toSubgroup.comap (ofAbsGaloisRat p) : Set GQ) := by
  rw [← ((map_continuous (toAbsoluteGalois p)).isClosedMap.isQuotientMap (map_continuous _) toAbsGaloisRat_surjective).isOpen_preimage]
  convert K.isOpen using 1; exact Set.ext fun _ => ofAbsGaloisRat_mem h

theorem nonempty (hS : IsPrimeSet K S) : Nonempty (FixedSeq K S) := by
  classical
  obtain ⟨V, hV, o⟩ := Cheb.exists_seq K
  obtain ⟨G, e⟩ := (o.mono fun m h => (⟨⟨V m, h.1⟩, rfl⟩ : ∃ G : OpenSubgroup GQ, G.toSubgroup = V m)).choice
  have hG : Z.IsFieldSeq K.toSubgroup fun m => G m := fun s => (hV s).trans (eventually_congr (e.mono fun m e => by rw [← e]))
  obtain ⟨n, w, hw⟩ := hS.exists_reps
  choose u hu using fun i => Z.exists_ofSeq_mem_prime K (w i)
  let K' : ℕ → LimitField p := fun m => (G m).comap (toAbsoluteGalois p).toMonoidHom (map_continuous (toAbsoluteGalois p))
  have hK : ∀ m g, g ∈ (K' m).toSubgroup ↔ toAbsoluteGalois p g ∈ G m := fun _ _ => .rfl
  refine ⟨hS.1, K', fun m => {x | ∃ i, x ∈ (Place.ofQ p (u i m)).prime (K' m)}, fun m g h => by rw [hK, h]; exact one_mem _,
    fun m g hg x => Exists.imp fun i => (Place.isPrimeSet_prime _ _).1 g hg x,
    ⟨n, fun m => ⟨Finset.univ.image fun i => (u i m).char, Finset.card_image_le.trans (by simp), ?_⟩⟩,
    fun s => by simp only [hK, toAbsGaloisRat_ofAbsGaloisRat]; exact hG s, fun v => ?_⟩
  · rintro _ ⟨i, g, -, rfl⟩
    exact ⟨(u i m).char, by simp, by rw [Place.char_smul, Place.ofQ, Place.char_ofSeq]; rfl⟩
  · have : Place.ofSeq p v ∈ S ↔ ∃ i, Place.ofSeq p v ∈ (w i).prime K :=
      ⟨hw.surj _, fun ⟨i, g, hg, e⟩ => e ▸ hS.1 g hg _ (hw.mem i)⟩
    refine this.trans (Iff.trans (exists_congr fun i => ?_) Ultrafilter.eventually_exists_iff.symm)
    rw [← Place.prime_eq_of_mem (hu i), hG.prime (u i) v]
    exact eventually_congr (.of_forall fun m => ((Z.IsFieldSeq.prime (L := K' m) (G := fun _ => G m)
      (Z.toGQ_ofSeq_mem_iff_eventually (G m)) (fun _ => u i m) fun _ => v m).trans eventually_const).symm)

variable (X : FixedSeq K S)

theorem isFixed (m : ℕ) : ∀ w ∈ X.S' m, w.IsFixed := fun w hw =>
  ((X.bdd.choose_spec m).choose_spec.2 w hw).imp fun _ h => h.2.symm
theorem isPrimeSet (m : ℕ) : IsPrimeSet (X.K' m) (X.S' m) :=
  let ⟨T, _, h⟩ := X.bdd.choose_spec m
  ⟨X.stable m, (T.finite_toSet.image Germ.const).subset (Set.image_subset_iff.2 h)⟩

abbrev Cl' (m : ℕ) : Type := Cl (X.K' m).toSubgroup (X.S' m)

def ClLim (c : ∀ m, X.Cl' m) (a : Cl K.toSubgroup S) : Prop :=
  ∃ s, ofSeq p s ∈ K.toSubgroup ∧ cl K S (ofSeq p s) = a ∧ ∀ᶠ m in NatHyperfilter, cl _ _ (ofAbsGaloisRat p (s m)) = c m

def HomLim {Q : Type} (f : ∀ m, X.Cl' m → Q) (F : Cl K.toSubgroup S → Q) : Prop :=
  ∀ s, ofSeq p s ∈ K.toSubgroup → ∀ᶠ m in NatHyperfilter, f m (cl _ _ (ofAbsGaloisRat p (s m))) = F (cl K S (ofSeq p s))

variable {X} in
theorem HomLim.apply {Q : Type} {f} {F : _ → Q} (h : X.HomLim f F) {c a} (k : X.ClLim c a) : ∀ᶠ m in NatHyperfilter, f m (c m) = F a := by
  obtain ⟨s, hs, rfl, e⟩ := k
  filter_upwards [h s hs, e] with m h e
  rw [← e, h]

def classField (U : OpenSubgroup (Cl K.toSubgroup S)) : LimitField p :=
  ⟨(U.toSubgroup.comap (toCl K.toSubgroup S).toMonoidHom).map K.toSubgroup.subtype,
    K.isOpen.isOpenMap_subtype_val _ (U.isOpen.preimage (map_continuous (toCl K.toSubgroup S)))⟩
theorem mem_classField {U : OpenSubgroup (Cl K.toSubgroup S)} {g : 𝔾 p} :
    g ∈ (classField U).toSubgroup ↔ g ∈ K.toSubgroup ∧ cl K S g ∈ U :=
  ⟨by rintro ⟨x, h, rfl⟩; exact ⟨x.2, by rw [Subgroup.coe_subtype, cl_coe]; exact h⟩,
    fun ⟨h, k⟩ => ⟨⟨g, h⟩, by rw [cl_of_mem h] at k; exact k, rfl⟩⟩
theorem unram_classField (U : OpenSubgroup (Cl K.toSubgroup S)) : UnramOutside K (classField U) S :=
  fun w hw x hx => mem_classField.2 ⟨hx.2, by rw [cl_eq_one_of_mem_I hw hx.1]; exact one_mem _⟩

variable [Fact p.Prime]
theorem fixed_classField {m} (U : OpenSubgroup (X.Cl' m)) : IsFixedField (classField U).toSubgroup :=
  isFixedField_of_unramOutside (X.fixed m) (X.isPrimeSet m) (X.isFixed m) (unram_classField U)

theorem proPClassGroup_ofAbsGaloisRat {m} (x : (X.K' m).toSubgroup) : cl _ _ (ofAbsGaloisRat p (toAbsoluteGalois p x)) = toCl _ (X.S' m) x := by
  rw [cl_of_mem ((ofAbsGaloisRat_mem (X.fixed m)).2 x.2), ← inv_mul_eq_one, ← map_inv, ← map_mul, ← cl_coe]
  by_contra h
  obtain ⟨U, hU, -⟩ := Cl.residually_p _ _ _ h
  exact hU (mem_classField.1 (X.fixed_classField U _ (by simp))).2

theorem exists_clLim (c : ∀ m, X.Cl' m) : ∃ a, X.ClLim c a := by
  choose x hx using fun m => toCl_surjective _ _ (c m)
  exact ⟨_, fun m => toAbsoluteGalois p (x m), (X.field _).2 (.of_forall fun m => (ofAbsGaloisRat_mem (X.fixed m)).2 (x m).2), rfl,
    .of_forall fun m => (X.proPClassGroup_ofAbsGaloisRat _).trans (hx m)⟩

variable {X} in
theorem HomLim.unique {Q : Type} {f g} {F : _ → Q} (h : X.HomLim f F) (k : X.HomLim g F) : ∀ᶠ m in NatHyperfilter, ∀ c, f m c = g m c := by
  obtain ⟨a, ha⟩ := X.exists_clLim fun m => Classical.epsilon fun c => f m c ≠ g m c
  filter_upwards [h.apply ha, k.apply ha] with m h k c
  by_contra hc
  exact Classical.epsilon_spec (p := fun c => f m c ≠ g m c) ⟨c, hc⟩ (h.trans k.symm)

variable {Q : Type} [CommGroup Q] [TopologicalSpace Q] [DiscreteTopology Q]

variable {X} in
theorem HomLim.unique_left {f} {F G : Cl K.toSubgroup S →ₜ* Q} (h : X.HomLim f F) (k : X.HomLim f G) : F = G := by
  have := Continuous.ext_on (Dense.preimage (f := ((↑) : K.toSubgroup → 𝔾 p)) (denseRange_ofSeq p) K.isOpen.isOpenMap_subtype_val)
    (map_continuous (F.comp (toCl _ S))) (map_continuous (G.comp (toCl _ S))) (by
      rintro ⟨_, hs⟩ ⟨s, rfl⟩
      obtain ⟨m, a, b⟩ := ((h s hs).and (k s hs)).exists
      rwa [a, cl_of_mem hs] at b)
  exact DFunLike.ext _ _ ((toCl_surjective _ _).forall.2 (congrFun this))

theorem exists_homs (hQ : ∃ n : ℕ, ∀ q : Q, q ^ p ^ n = 1) (F : Cl K.toSubgroup S →ₜ* Q) :
    ∃ f : ∀ m, X.Cl' m →ₜ* Q, X.HomLim (fun m => f m) F := by
  obtain ⟨f, hl, hf⟩ := Z.exists_locallyConstant_seq (L := K) (f := F.comp (toCl _ S))
    ((IsLocallyConstant.iff_continuous _).2 (map_continuous _))
  have h1 : ∀ᶠ m in NatHyperfilter, ∀ a, ofAbsGaloisRat p a ∈ (X.K' m).toSubgroup → ∀ b, ofAbsGaloisRat p b ∈ (X.K' m).toSubgroup → f m (a * b) = f m a * f m b := by
    refine Z.los_eventually_forall fun a ha => Z.los_eventually_forall fun b hb => ?_
    rw [← X.field] at ha hb
    filter_upwards [hf a ha, hf b hb, hf (a * b) (by rw [map_mul]; exact mul_mem ha hb)] with m x y z
    rw [x, y, ← map_mul]; exact z.trans (congrArg _ (Subtype.ext (map_mul _ _ _)))
  have h2 : ∀ᶠ m in NatHyperfilter, ∀ v, Place.ofQ p v ∉ X.S' m → ∀ a ∈ v.I, ofAbsGaloisRat p a ∈ (X.K' m).toSubgroup → f m a = 1 := by
    refine Z.los_eventually_forall fun v hv => Z.los_eventually_forall fun a hI => Z.los_eventually_imp fun ha => ?_
    rw [Ultrafilter.eventually_not, ← X.set] at hv
    filter_upwards [hf a ((X.field a).2 ha)] with m x
    exact x.trans ((congrArg F (toCl_inertia hv (Z.ofSeq_mem_I hI))).trans (map_one F))
  have : ∀ᶠ m in NatHyperfilter, ∃ g : X.Cl' m →ₜ* Q, ∀ x, g (toCl _ _ x) = f m (toAbsoluteGalois p x) := by
    filter_upwards [h1, h2] with m h1 h2
    have mem := fun x : (X.K' m).toSubgroup => (ofAbsGaloisRat_mem (X.fixed m)).2 x.2
    refine Cl.exists_lift (fun a ha => ⟨⟨⊥, isOpen_discrete _⟩, ha, hQ⟩)
      ⟨MonoidHom.mk' (fun x : (X.K' m).toSubgroup => f m (toAbsoluteGalois p x)) fun x y => by simpa using h1 _ (mem x) _ (mem y),
        (hl m).continuous.comp ((map_continuous (toAbsoluteGalois p)).comp continuous_subtype_val)⟩ fun w hw x hx => ?_
    show f m (toAbsoluteGalois p x) = 1
    by_cases h : w.IsFixed
    · obtain ⟨v, -, ⟨g, hg, e⟩, -, hI, -⟩ := h.exists_qPlace
      exact h2 v (fun h => hw (e ▸ X.stable m g (X.fixed m g hg) _ h)) _ (hI.1 hx) (mem x)
    · rw [Place.IsMoving.toAbsoluteGalois_eq_one_of_mem_inertia h hx]; simpa using h1 1 (by simp) 1 (by simp)
  obtain ⟨g, hg⟩ := Filter.skolem.1 this
  refine ⟨g, fun s hs => ?_⟩
  filter_upwards [hg, hf s hs, (X.field s).1 hs] with m a b c
  rw [cl_of_mem c, cl_of_mem hs, a, toAbsGaloisRat_ofAbsGaloisRat, b]; rfl

theorem exists_lim [Finite Q] (hQ : ∃ n : ℕ, ∀ q : Q, q ^ p ^ n = 1) (f : ∀ m, X.Cl' m →ₜ* Q) :
    ∃ F : Cl K.toSubgroup S →ₜ* Q, X.HomLim (fun m => f m) F := by
  let U : ∀ m, OpenSubgroup (X.Cl' m) := fun m => ⟨(f m).toMonoidHom.ker, (isOpen_discrete {1}).preimage (map_continuous (f m))⟩
  let V : ℕ → Subgroup GQ := fun m => (classField (U m)).toSubgroup.comap (ofAbsGaloisRat p)
  have hV : ∀ m a, a ∈ V m ↔ ofAbsGaloisRat p a ∈ (X.K' m).toSubgroup ∧ f m (cl _ _ (ofAbsGaloisRat p a)) = 1 := fun m a => mem_classField
  have hI : ∀ m v, Place.ofQ p v ∉ X.S' m → ∀ a ∈ v.I, f m (cl _ _ (ofAbsGaloisRat p a)) = 1 := fun m v hv a ha => by
    rw [cl_eq_one_of_mem_I (g := ofAbsGaloisRat p a) hv (Z.ofSeq_mem_I (.of_forall fun _ => ha)), map_one]
  obtain ⟨M, hM⟩ : ∃ M : GaloisSeq p, ∀ᶠ m in NatHyperfilter, M.U m ≤ V m := by
    obtain ⟨M, hM⟩ := Cheb.exists_le K
    obtain ⟨N, hn, hN, k, hk⟩ := Cheb.exists_fixed_pow K
    obtain ⟨n, hQ⟩ := hQ
    obtain ⟨B, hB⟩ := M.bdd_index
    obtain ⟨B1, hB1⟩ := M.bdd_ram
    obtain ⟨B2, hB2⟩ := X.bdd
    have h1 : ∀ᶠ m in NatHyperfilter, ∀ a ∈ M.U m, ofAbsGaloisRat p a ∈ (X.K' m).toSubgroup :=
      Z.los_eventually_forall fun s hs => (X.field s).1 (hM ((M.ofSeq_mem_field s).2 hs))
    have h2 : ∀ᶠ m in NatHyperfilter, ∀ a ∈ N, ofAbsGaloisRat p (a ^ p ^ k) ∈ (X.K' m).toSubgroup :=
      Z.los_eventually_forall fun s hs => (X.field (s ^ p ^ k)).1 (by rw [map_pow]; exact hk _ ((Z.toGQ_ofSeq_mem_iff_eventually ⟨N, hN⟩ s).2 hs))
    refine GaloisSeq.exists_core (Nat.card Q * B) (B1 + B2) (k + n) N hn hN ?_
    filter_upwards [h1, h2] with m h1 h2
    obtain ⟨T1, c1, r1⟩ := hB1 m
    obtain ⟨T2, c2, r2⟩ := hB2 m
    refine ⟨isOpen_comap (X.fixed_classField _), ?_, ⟨T1 ∪ T2, (Finset.card_union_le _ _).trans (by omega), fun v hv a ha => ?_⟩, fun a ha => ?_⟩
    · have := (M.U m).quotient_finite_of_isOpen (M.isOpen m)
      have : (M.U m).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      refine ((index_comap (X.fixed_classField _)).trans (Subgroup.index_map_subtype _)).trans_le (Nat.mul_le_mul ?_ ?_)
      · exact ((Subgroup.index_comap_of_surjective _ (toCl_surjective _ _)).trans (Subgroup.index_ker _)).trans_le (Subgroup.card_le_card_group _)
      · rw [← index_comap (X.fixed m)]; exact (Subgroup.index_antitone (H := M.U m) h1).trans (hB m)
    · rw [Finset.notMem_union] at hv
      refine (hV m a).2 ⟨h1 a (r1 v hv.1 ha), hI m v (fun h => ?_) a ha⟩
      obtain ⟨l, hl, e⟩ := r2 _ h
      exact hv.2 (Germ.const_inj.1 (e.trans (Place.char_ofSeq _)) ▸ hl)
    · rw [hV, pow_add, pow_mul, map_pow]
      refine ⟨pow_mem (h2 a ha) _, (congrArg (f m) (cl_coe (⟨_, h2 a ha⟩ ^ p ^ n))).trans ?_⟩
      rw [map_pow (toCl _ _), map_pow (f m), hQ]
  have le : M.field ≤ K := LimitField.le_of_ofSeq fun s hs => (X.field s).2
    ((hM.and ((M.ofSeq_mem_field s).1 hs)).mono fun m h => ((hV _ _).1 (h.1 h.2)).1)
  have mem : ∀ {g : K.toSubgroup} {s}, g.1⁻¹ * ofSeq p s ∈ M.field.toSubgroup → ∀ᶠ m in NatHyperfilter, ofAbsGaloisRat p (s m) ∈ (X.K' m).toSubgroup :=
    fun {g s} h => (X.field s).1 (Place.Aux.mem g.2 (le h))
  have : ∀ g : K.toSubgroup, ∃ q, ∀ s, g.1⁻¹ * ofSeq p s ∈ M.field.toSubgroup → ∀ᶠ m in NatHyperfilter, f m (cl _ _ (ofAbsGaloisRat p (s m))) = q := fun g => by
    obtain ⟨s, hs⟩ := M.field.exists_ofSeq g
    refine ⟨ulim fun m => f m (cl _ _ (ofAbsGaloisRat p (s m))), fun t ht => ?_⟩
    filter_upwards [hM, mem hs, eventually_apply_ultralimit (.of_discrete id) fun m => f m (cl _ _ (ofAbsGaloisRat p (s m))),
      (M.ofSeq_mem_field (s⁻¹ * t)).1 (by simpa using Place.Aux.tr (Place.Aux.sy hs) ht)] with m a b c d
    have e := (hV m ((s m)⁻¹ * t m)).1 (a d)
    rw [← mul_inv_cancel_left (s m) (t m), map_mul, cl_mul b e.1, map_mul, e.2, mul_one]; exact c
  choose F hF using this
  let F' : K.toSubgroup →* Q := .mk' F fun x y => by
    obtain ⟨s, hs⟩ := M.field.exists_ofSeq x
    obtain ⟨t, ht⟩ := M.field.exists_ofSeq y
    obtain ⟨m, a, b, c, d, e⟩ := ((mem hs).and ((mem ht).and ((hF x s hs).and ((hF y t ht).and (hF (x * y) (s * t) (by
      rw [← QuotientGroup.eq, map_mul]
      exact congrArg₂ (· * ·) ((QuotientGroup.eq (s := M.field.toSubgroup)).2 hs) ((QuotientGroup.eq (s := M.field.toSubgroup)).2 ht))))))).exists
    rw [← c, ← d, ← e, Pi.mul_apply, map_mul, cl_mul a b, map_mul]
  have hc : Continuous F := IsLocallyConstant.continuous <| (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    filter_upwards [(continuous_subtype_val.tendsto x).eventually (M.field.eventually_mem x)] with y hy
    obtain ⟨s, hs⟩ := M.field.exists_ofSeq y
    obtain ⟨m, a, b⟩ := ((hF y s hs).and (hF x s (Place.Aux.tr hy hs))).exists
    rw [← a, b]
  obtain ⟨G, hG⟩ := Cl.exists_lift (S := S) (fun a ha => ⟨⟨⊥, isOpen_discrete _⟩, ha, hQ⟩) ⟨F', hc⟩ fun w hw x hx => by
    obtain ⟨g, v, rfl⟩ := w.exists_eq_smul_ofSeq
    obtain ⟨t, ht⟩ := M.field.exists_ofSeq g
    obtain ⟨s, hs, e⟩ := exists_ofSeq_of_mem_limSub (Place.Aux.mem_I.1 hx) M.field
    have hv : ofSeq p t • Place.ofSeq p v ∉ S := fun h => hw (by
      simpa [mul_smul] using X.stableS _ (le (Subgroup.Normal.mem_comm (H := M.field.toSubgroup) inferInstance (Place.Aux.sy ht))) _ h)
    rw [Place.ofSeq_smul, X.set, ← Ultrafilter.eventually_not] at hv
    obtain ⟨m, a, b⟩ := (hv.and (hF x (t * s * t⁻¹) (by
      rw [← QuotientGroup.eq]
      simp [← (QuotientGroup.eq (s := M.field.toSubgroup)).2 ht, ← (QuotientGroup.eq (s := M.field.toSubgroup)).2 e, mul_assoc]))).exists
    exact b.symm.trans (hI m _ a _ (by simpa [QPlace.mem_I_smul, mul_assoc] using hs m))
  refine ⟨G, fun s hs => ?_⟩
  rw [cl_of_mem hs, hG]
  exact hF ⟨_, hs⟩ s (by simp)

section Measure
open Iwasawa
variable {A G H : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H]

variable (A) in
def toFin (f : G →ₜ* Q) : Iwasawa A G →ₐ[A] MonoidAlgebra A Q :=
  toGroupRing A f.toMonoidHom ((isOpen_discrete {1}).preimage (map_continuous f))

theorem toFin_eq (f : G →ₜ* Q) : ∃ (U : OpenSubgroup G) (a : G ⧸ U.toSubgroup →* Q), (∀ x, x ∈ U ↔ f x = 1) ∧
    (∀ x : G, a x = f x) ∧ ∀ θ, toFin A f θ = MonoidAlgebra.mapDomainAlgHom A A a (proj U θ) :=
  ⟨⟨f.toMonoidHom.ker, (isOpen_discrete {1}).preimage (map_continuous f)⟩, QuotientGroup.kerLift f.toMonoidHom,
    fun _ => .rfl, fun _ => rfl, fun _ => rfl⟩

theorem toFin_push {Q' : Type} [CommGroup Q'] [TopologicalSpace Q'] [DiscreteTopology Q'] (f : G →ₜ* Q) (g : H →ₜ* Q')
    (φ : G →ₜ* H) (ψ : Q →* Q') (h : ∀ x, ψ (f x) = g (φ x)) (θ : Iwasawa A G) :
    MonoidAlgebra.mapDomainAlgHom A A ψ (toFin A f θ) = toFin A g (push A φ θ) := by
  obtain ⟨U, a, hU, ha, e⟩ := toFin_eq (A := A) f
  obtain ⟨V, b, hV, hb, e'⟩ := toFin_eq (A := A) g
  rw [e, e', proj_push φ U V fun x hx => by rw [hV, ← h, (hU x).1 hx, map_one]]
  induction proj U θ using Level.induction with
  | single x a => simp [ha, hb, h]
  | add x y hx hy => simp only [map_add, hx, hy]

local instance (U : OpenSubgroup (Cl K.toSubgroup S)) : DiscreteTopology (_ ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen

theorem exists_quo (U : OpenSubgroup (Cl K.toSubgroup S)) :
    ∃ f : ∀ m, X.Cl' m →ₜ* _ ⧸ U.toSubgroup, X.HomLim (fun m => f m) QuotientGroup.mk :=
  X.exists_homs ((Cl.exists_pow_mem U).imp fun _ h => QuotientGroup.forall_mk.2 fun a => (QuotientGroup.eq_one_iff _).2 (h a))
    ⟨QuotientGroup.mk' U.toSubgroup, QuotientGroup.continuous_mk⟩

def quo (U : OpenSubgroup (Cl K.toSubgroup S)) : ∀ m, X.Cl' m →ₜ* _ ⧸ U.toSubgroup := (X.exists_quo U).choose
theorem quo_spec (U : OpenSubgroup (Cl K.toSubgroup S)) : X.HomLim (fun m => X.quo U m) QuotientGroup.mk := (X.exists_quo U).choose_spec

omit [Fact p.Prime] in
variable {X} in
theorem HomLim.comp {Q Q' : Type} {f} {F : _ → Q} (h : X.HomLim f F) (ψ : Q → Q') : X.HomLim (fun m c => ψ (f m c)) fun a => ψ (F a) :=
  fun s hs => (h s hs).mono fun _ => congrArg ψ

variable [IsLocalRing A]

def measure : (∀ m, Iwasawa A (X.Cl' m)) →+* Iwasawa (UltraRing A) (Cl K.toSubgroup S) :=
  UltraRing.limMeasure (fun U m => (toFin A (X.quo U m)).toRingHom) fun U V h =>
    (((X.quo_spec U).comp (QuotientGroup.map U.toSubgroup V.toSubgroup (.id _) h)).unique (X.quo_spec V)).mono fun m e θ =>
      (toFin_push (X.quo U m) (X.quo V m) (.id _) _ e θ).trans (by rw [push_id]; rfl)

theorem proj_measure (θ : ∀ m, Iwasawa A (X.Cl' m)) (U) :
    proj U (X.measure θ) = UltraRing.mkGroupRing fun m => toFin A (X.quo U m) (θ m) := rfl

theorem mkGroupRing_single {Q : Type} [CommGroup Q] [Finite Q] {x : ℕ → MonoidAlgebra A Q} {q : Q} {a : ℕ → A}
    (h : ∀ᶠ m in NatHyperfilter, x m = .single q (a m)) : UltraRing.mkGroupRing x = .single q (UltraRing.mk a) := by
  classical
  ext g
  rw [UltraRing.coeff_mkGroupRing, UltraRing.mk_congr (b := if q = g then a else 0)
    (h.mono fun m h => by split_ifs <;> simp [*])]
  split_ifs <;> simp [*]

theorem measure_algebraMap (a : ℕ → A) :
    (X.measure fun m => algebraMap A (Iwasawa A (X.Cl' m)) (a m)) = algebraMap (UltraRing A) _ (UltraRing.mk a) :=
  Iwasawa.ext fun U => by
    rw [proj_measure, proj_algebraMap]; exact mkGroupRing_single (.of_forall fun m => AlgHom.commutes _ _)

theorem measure_of {c a} (h : X.ClLim c a) : (X.measure fun m => Iwasawa.of A (c m)) = Iwasawa.of _ a :=
  Iwasawa.ext fun U => by
    rw [proj_measure, proj_of, ← map_one UltraRing.mk]
    exact mkGroupRing_single (((X.quo_spec U).apply h).mono fun m e => by rw [← e]; exact toGroupRing_of _ _ _)

theorem push_measure (Y : FixedSeq L T) (hK : K ≤ L) (hS : T ⊆ S) (φ : ∀ m, X.Cl' m →ₜ* Y.Cl' m)
    (hφ : ∀ᶠ m in NatHyperfilter, ∀ g ∈ (X.K' m).toSubgroup, φ m (cl _ _ g) = cl _ _ g) (θ : ∀ m, Iwasawa A (X.Cl' m)) :
    push _ (Cl.map (K := L.toSubgroup) (L := K.toSubgroup) hK hS) (X.measure θ) = Y.measure fun m => push A (φ m) (θ m) := Iwasawa.ext fun V => by
  obtain ⟨U, h⟩ := Iwasawa.exists_level (Cl.map (K := L.toSubgroup) (L := K.toSubgroup) hK hS) V
  rw [proj_push _ U V h, proj_measure, proj_measure]
  let ψ := QuotientGroup.map U.toSubgroup V.toSubgroup (Cl.map (K := L.toSubgroup) (L := K.toSubgroup) hK hS).toMonoidHom h
  refine UltraRing.mkGroupRing_push ψ ((((X.quo_spec U).comp ψ).unique (g := fun m c => Y.quo V m (φ m c)) fun s hs => ?_).mono
    fun m e => toFin_push _ _ _ _ e _)
  filter_upwards [hφ, (X.field s).1 hs, Y.quo_spec V s (hK hs)] with m a b c
  rw [a _ b, c, ← Cl.map_cl (K := L.toSubgroup) hK hS hs]; rfl

end Measure
end FixedSeq
end ArtinSoluble
